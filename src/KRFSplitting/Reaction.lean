import KRFSplitting.Eigen

/-! # Reaction term for the Ricci tensor in a moving orthonormal frame

The library's curvatureRicciContractionAt has the sign appearing with
coefficient +2 in the gauge evolution. Averaging a Ricci eigenframe and its
image by J expresses the contraction using only holomorphic bisections.
-/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 900000

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

theorem contraction_in_eigenframe (g : SmoothRiemannianMetric I M) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℝ (TangentSpace I x))
    (ρ : ι → ℝ) (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hd : ∀ i, ricEndoRaisedFib g x (e i) = ρ i • e i) (v w : TangentSpace I x) :
    curvatureRicciContractionAt g x (vec2 v w) =
      ∑ i, ρ i * paperRm g x v (e i) w (e i) := by
  rw [curvatureRicciContractionAt_apply_eq_sum_orthonormalBasis g x e he]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  have hs : metricRm04StandardAt g x (ρ i • e i) v w (e i) =
      ρ i * metricRm04StandardAt g x (e i) v w (e i) := a.smul_left _ _ _ _ _
  have ha : metricRm04StandardAt g x (e i) v w (e i) =
      -metricRm04StandardAt g x v (e i) w (e i) := a.anti_first _ _ _ _
  rw [hd, hs, ha, paperRm]

theorem IsKahler.contraction_bisec (hk : IsKahler g J) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℝ (TangentSpace I x))
    (ρ : ι → ℝ) (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hd : ∀ i, ricEndoRaisedFib g x (e i) = ρ i • e i) (v : TangentSpace I x) :
    2 * curvatureRicciContractionAt g x (vec2 v v) =
      ∑ i, ρ i * bisec (paperRm g x) (J x) v (e i) := by
  let f := e.map (hk.linearEquiv x)
  have hf (i j : ι) : g.inner x (f i) (f j) = if i = j then 1 else 0 :=
    (hk.orthogonal x (e i) (e j)).trans (he i j)
  have hfd (i : ι) : ricEndoRaisedFib g x (f i) = ρ i • f i := by
    change ricEndoRaisedFib g x (J x (e i)) = ρ i • J x (e i)
    rw [hk.ricci_commutes, hd, map_smul]
  have s := congrArg₂ (· + ·) (contraction_in_eigenframe g x e ρ he hd v v)
    (contraction_in_eigenframe g x f ρ hf hfd v v)
  rw [← two_mul, ← Finset.sum_add_distrib] at s
  refine s.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [(hk.identities x).b_sectional, mul_add]
  rfl


theorem IsKahler.bisec_sum (hk : IsKahler g J) (x : M)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (v : TangentSpace I x) :
    ∑ i, bisec (paperRm g x) (J x) v (e i) = 2 * ricciTensor g x v v := by
  have hj (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (J x (e i)) (J x (e j)) = if i = j then 1 else 0 :=
    (hk.orthogonal x _ _).trans (he i j)
  have r := sectional_trace g x v (J x ∘ e) hj
  simp only [Function.comp_apply] at r
  simp_rw [(hk.identities x).b_sectional]
  rw [Finset.sum_add_distrib, sectional_trace g x v e he, r,
    metricRicciAt_apply_eq_ricciTensor, two_mul]

theorem IsKahler.contraction_bounds (hk : IsKahler g J) (x : M) (hb : BKAt g J x)
    (v : TangentSpace I x) :
    0 ≤ curvatureRicciContractionAt g x (vec2 v v) ∧
    curvatureRicciContractionAt g x (vec2 v v) ≤ metricScalarAt g x * ricciTensor g x v v := by
  have bk := (complexBK_iff (hk.identities x)).mp hb
  obtain ⟨e,ρ,he,hd,hn,hs⟩ := hk.ricci_eigenframe x hb
  have hc := hk.contraction_bisec x e ρ he hd v
  have lower := Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_nonneg (hn i) (bk v (e i))
  have upper : ∑ i, ρ i * bisec (paperRm g x) (J x) v (e i) ≤
      metricScalarAt g x * ∑ i, bisec (paperRm g x) (J x) v (e i) := by
    rw [Finset.mul_sum, ← hs]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := ρ) (fun j _ => hn j) hi) (bk v (e i))
  rw [hk.bisec_sum x e he v] at upper
  constructor
  · linarith only [lower, hc]
  · linarith only [upper, hc]

theorem IsKahler.contraction_on_kernel (hk : IsKahler g J) (x : M) (hb : BKAt g J x)
    {v : TangentSpace I x} (hv : ricciTensor g x v v = 0) (w : TangentSpace I x) :
    curvatureRicciContractionAt g x (vec2 v w) = 0 := by
  obtain ⟨e,ρ,he,hd,_,_⟩ := hk.ricci_eigenframe x hb
  rw [contraction_in_eigenframe g x e ρ he hd]
  simp only [(hk.ricci_null_iff x hb v).mp hv, mul_zero, Finset.sum_const_zero]

theorem IsKahler.contraction_symm (hk : IsKahler g J) (x : M) (hb : BKAt g J x)
    (v w : TangentSpace I x) :
    curvatureRicciContractionAt g x (vec2 v w) = curvatureRicciContractionAt g x (vec2 w v) := by
  obtain ⟨e,ρ,he,hd,_,_⟩ := hk.ricci_eigenframe x hb
  rw [contraction_in_eigenframe g x e ρ he hd, contraction_in_eigenframe g x e ρ he hd]
  exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) ((hk.identities x).pair _ _ _ _)

end AncientKRF

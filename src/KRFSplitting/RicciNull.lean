import KRFAdvanced.Ricci
import KRFSplitting.Null

/-! # The complex Ricci kernel coincides with the full curvature nullity. -/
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

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem paperRm_smul (g : SmoothRiemannianMetric I M) (x : M)
    (a : ℝ) (u v z w : TangentSpace I x) :
    paperRm g x (a • u) v z w = a * paperRm g x u v z w := by
  have A := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  have eq : metricRm04StandardAt g x (a • u) v z w =
      a * metricRm04StandardAt g x u v z w := A.smul_left _ _ _ _ _
  rw [paperRm, paperRm, eq, mul_neg]

theorem IsKahler.ricci_trace (hk : IsKahler g J) (x : M) (v : TangentSpace I x) :
    ∑ i, bisec (paperRm g x) (J x) v (smoothOrthoFrameBasis g x i) =
      2 * ricciTensor g x v v := by
  let e := smoothOrthoFrameBasis g x
  have he (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (e i) (e j) = if i = j then 1 else 0 := by
    have : NeZero (Module.finrank ℝ E) :=
      ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
    simp only [e, smoothOrthoFrameBasis_apply]
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  have hj (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (J x (e i)) (J x (e j)) = if i = j then 1 else 0 :=
    (hk.orthogonal x _ _).trans (he i j)
  have alg := hk.identities x
  change ∑ i, bisec _ _ v (e i) = _
  simp_rw [alg.b_sectional]
  rw [Finset.sum_add_distrib, sectional_trace g x v e he]
  have r := sectional_trace g x v (J x ∘ e) hj
  simp only [Function.comp_apply] at r
  rw [r, metricRicciAt_apply_eq_ricciTensor, two_mul]

theorem IsKahler.ricci_J_diag (hk : IsKahler g J) (x : M) (v : TangentSpace I x) :
    ricciTensor g x (J x v) (J x v) = ricciTensor g x v v := by
  have k := hk.ricci_trace x (J x v)
  simp_rw [(hk.identities x).b_J] at k
  linarith only [k, hk.ricci_trace x v]

theorem IsKahler.ricci_J (hk : IsKahler g J) (x : M) (v w : TangentSpace I x) :
    ricciTensor g x (J x v) (J x w) = ricciTensor g x v w := by
  have k := hk.ricci_J_diag x (v+w)
  simp only [map_add, add_apply, hk.ricci_J_diag,
    ricciTensor_symm g x w v, ricciTensor_symm g x (J x w) (J x v)] at k
  linarith only [k]

theorem IsKahler.ricci_cauchy (hk : IsKahler g J) (x : M)
    (hb : BKAt g J x) (v w : TangentSpace I x) :
    (ricciTensor g x v w)^2 ≤ ricciTensor g x v v * ricciTensor g x w w := by
  have q (a : ℝ) : 0 ≤ ricciTensor g x v v * (a*a) + 2 * ricciTensor g x v w * a +
      ricciTensor g x w w := by
    have nn := ricci_nonneg hk x hb (a • v + w)
    rw [metricRicciAt_apply_eq_ricciTensor] at nn
    simp only [map_smul, map_add, add_apply, smul_apply,
      smul_eq_mul, ricciTensor_symm g x w v] at nn
    linarith only [nn]
  have hd := discrim_le_zero q
  unfold discrim at hd
  linarith only [hd]

theorem IsKahler.ricci_kernel (hk : IsKahler g J) (x : M)
    (hb : BKAt g J x) (v : TangentSpace I x) :
    ricciTensor g x v v = 0 ↔ v ∈ LinearMap.ker (ricciTensor g x).toLinearMap := by
  rw [LinearMap.mem_ker]
  change _ ↔ ricciTensor g x v = 0
  constructor
  · intro h
    ext w
    have k := hk.ricci_cauchy x hb v w
    rw [h, zero_mul] at k
    exact sq_eq_zero_iff.mp (le_antisymm k (sq_nonneg _))
  · intro h
    rw [h]
    rfl

theorem IsKahler.ricci_null_iff (hk : IsKahler g J) (x : M) (hb : BKAt g J x)
    (v : TangentSpace I x) :
    ricciTensor g x v v = 0 ↔ ∀ u y w, paperRm g x v u y w = 0 := by
  have a := hk.identities x
  have bk := (complexBK_iff a).mp hb
  have tr := hk.ricci_trace x v
  constructor
  · intro h
    rw [h, mul_zero] at tr
    have each := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => bk v (smoothOrthoFrameBasis g x i))).mp tr
    exact a.null_curvature (paperRm_smul g x) bk
      (a.null_of_basis (paperRm_smul g x) (smoothOrthoFrameBasis g x) bk
        (fun i => each i (Finset.mem_univ _)))
  · intro h
    simp only [bisec, h, Finset.sum_const_zero] at tr
    linarith only [tr]

end AncientKRF

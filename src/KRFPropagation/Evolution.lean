import KRFPropagation.Clock
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.IntrinsicDerivation

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Propagation
open Harnack Harnack.Height Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 1100000

/-- Cauchy–Schwarz for Ricci, summed over the two tensor indices. -/
theorem ricci_sq (hj : IsKahler g J) (hb : BKAt g J x) :
    normSq0S g x 2 (metricRicciAt g x) ≤ (metricScalarAt g x)^2 := by
  let ι := Fin (Module.finrank ℝ E)
  let e := smoothOrthoFrameBasis g x
  have he (i j : ι) : g.inner x (e i) (e j) = if i = j then 1 else 0 := by
    simp only [e, smoothOrthoFrameBasis_apply]
    have : NeZero (Module.finrank ℝ E) :=
      ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  let idx : (ι × ι) ≃ (Fin 2 → ι) :=
    ⟨fun p => ![p.1,p.2], fun m => (m 0,m 1), fun _ => rfl,
      fun m => by funext i; fin_cases i <;> rfl⟩
  have eq (p : ι × ι) :
      metricRicciAt g x (fun i => e (idx p i)) = ricciTensor g x (e p.1) (e p.2) := by
    rw [show (fun i => e (idx p i)) = vec2 (I := I) (e p.1) (e p.2) by
      funext i; fin_cases i <;> rfl,metricRicciAt_apply_eq_ricciTensor]
  rw [normSq0S_identity_eq_sum_sq (I := I) g x 2 e
    (metricInverseInBasis_identity_of_orthonormal g e he)]
  simp only [TensorField.Coordinates.component0S_apply]
  rw [← Equiv.sum_comp idx, Fintype.sum_prod_type,metricScalar_eq_scal,
    scalarCurv_eq_orthonormal_trace g x e he,sq (∑ i, ricciTensor g x (e i) (e i)),Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [eq]
  exact hj.ricci_cauchy x hb _ _

variable [SigmaCompactSpace M] {F : AncientFlow I M}

theorem scalar_heat (h : F.KappaSolution J κ) (ht : t < 0) (x : M) :
    ScalarJet F.S t x F.S.scalar (heat F.S t x F.S.scalar) ∧
    heat F.S t x F.S.scalar ≤ 2 * (F.S.scalar t x)^2 := by
  have ht' : (Iic (0:ℝ)) ∈ 𝓝 t := Iic_mem_nhds ht
  have hd := (scalar_curvature_evolution F.S F.onPast ⟨t,ht⟩ x).hasDerivAt ht'
  constructor
  · have hs : ContMDiff I 𝓘(ℝ,ℝ) ∞ (F.S.scalar t) := by
      have hs := scalar_joint F.S F.onPast
      have ed : ContMDiff I (𝓘(ℝ,ℝ).prod I) ∞ (fun y : M => (t,y)) :=
        (contMDiff_const (c := t)).prodMk contMDiff_id
      have q := hs.comp_contMDiff ed (fun _ => ⟨ht,mem_univ _⟩)
      exact q
    exact ⟨regular_of_smooth _ _ hs,hd.differentiableAt.hasDerivAt,rfl⟩
  · unfold heat
    rw [hd.deriv, add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (ricci_sq (h.kahler t ht.le) (h.bk t ht.le x)) (by norm_num)


end Propagation
end AncientKRF

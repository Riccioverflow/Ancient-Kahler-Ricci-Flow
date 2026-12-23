import KRFRank.RicciTraceFrame
import KRFRank.Pair

/-! # Comparing the contractions in the elliptic and evolution equations -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1000000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
theorem orth_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Module.Basis ι ℝ (TangentSpace I x))
    (hf : ∀ i j, g.inner x (f i) (f j) = if i = j then 1 else 0)
    (w : TangentSpace I x) : ∑ i, g.inner x (f i) w • f i = w := by
  have hc (i) : g.inner x (f i) w = f.repr w i := by
    conv_lhs => rw [← f.sum_repr w]
    simp only [map_sum,map_smul,smul_eq_mul,hf]
    simp
  simp_rw [hc]
  exact f.sum_repr w

omit [I.Boundaryless] in
theorem ricci_square_apply (g : SmoothRiemannianMetric I M) (x : M)
    (z : TangentSpace I x) :
    ricciSquare g x (vec2 z z) = ricciTensor g x (ricciSharp g x z) z := by
  obtain ⟨f,hf⟩ := exists_orthonormal_basis g x
  rw [orth_ricci_square (e := f) hf,ricciTensor_symm g x (ricciSharp g x z) z]
  conv_rhs => rw [← orth_coordinates f hf (ricciSharp g x z)]
  simp only [map_sum,map_smul,smul_eq_mul,inner_ricciSharp_right]
  exact Finset.sum_congr rfl fun i _ => congrArg (ricciTensor g x z (f i) * ·)
    (ricciTensor_symm g x (f i) z)

theorem rmRicci_eq (hk : IsKahler g J) (hb : BKAt g J x)
    (z : TangentSpace I x) :
    rmRicciContraction g x (vec2 z z) = curvatureRicciContractionAt g x (vec2 z z) := by
  obtain ⟨f,r,hf,hr,_⟩ := hk.ricci_eigenframe x hb
  have hdiag (i j) : ricciTensor g x (f j) (f i) = r j * (if j = i then 1 else 0) := by
    rw [← inner_ricEndoRaisedFib,hr,map_smul,smul_apply,smul_eq_mul,hf]
  rw [orth_ricci_contraction (e := f) hf hk,contraction_in_eigenframe g x f r hf hr]
  apply Finset.sum_congr rfl
  intro i _
  simp [hdiag,mul_ite,mul_comm]

theorem hermitian_curvature_ricci (hk : IsKahler g J) (hb : BKAt g J x)
    (z : TangentSpace I x) :
    curvatureRicciContractionAt g x (vec2 (J x z) (J x z)) =
      curvatureRicciContractionAt g x (vec2 z z) := by
  obtain ⟨f,r,hf,hr,_⟩ := hk.ricci_eigenframe x hb
  have h := hk.contraction_bisec x f r hf hr (J x z)
  simp only [(hk.identities x).b_J] at h
  linarith only [h,hk.contraction_bisec x f r hf hr z]

theorem hermitian_square (hk : IsKahler g J) (x : M) (z : TangentSpace I x) :
    ricciTensor g x (ricciSharp g x (J x z)) (J x z) =
      ricciTensor g x (ricciSharp g x z) z := by
  rw [sharp_eq_raised,hk.ricci_commutes,hk.ricci_J,sharp_eq_raised]

end AncientKRF.TwoPlanes
end

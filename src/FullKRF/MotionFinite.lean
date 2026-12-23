import FullKRF.MotionMinimize
import FullKRF.MotionProfile

/-! # Conjugacy finiteness for finite group actions on closed Riemannian manifolds -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Conjugacy
set_option maxHeartbeats 850000

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Motion
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped ContDiff Manifold ENNReal
open _root_.Metric
variable {X : Type*} [MetricSpace X]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [ChartedSpace H X] [IsManifold I ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace I x)]
  [IsRiemannianManifold I X]
  [IsContinuousRiemannianBundle E (fun x : X => TangentSpace I x)]



open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
variable [FiniteDimensional ℝ E] [CompactSpace X]
  (g : SmoothRiemannianMetric I X) (hE : IsMetricNorm g)

include hE


variable [NeZero (Module.finrank ℝ E)]

theorem extend_segments {R r : ℝ} (hr : 0 < r) (hr' : r ≤ R)
    (hm : ∀ x : X, ∀ v : TangentSpace I x, Real.sqrt (g.inner x v v) ≤ R →
      dist x (expMapIntrinsic g hE x v) = Real.sqrt (g.inner x v v)) :
    Extends X r := by
  intro x y hd hd'
  obtain ⟨v,hv,he⟩ := minimizing_vector g hE x y
  let t := r / dist x y
  have ht : 1 ≤ t := (one_le_div hd).mpr hd'.le
  have ht' : 0 < t := div_pos hr hd
  have hr₁ : Real.sqrt (g.inner x (t • v) (t • v)) = r := by
    simp only [map_smul,smul_apply,smul_eq_mul,← mul_assoc,← sq]
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht'.le,he]
    exact div_mul_cancel₀ r hd.ne'
  refine ⟨expMapIntrinsic g hE x (t • v),
    (hm x _ (hr₁.trans_le hr')).trans hr₁,?_⟩
  conv_lhs => rw [← hv,expMapIntrinsic_def,expMapIntrinsic_def,intrinsicGeodesic_smul]
  refine (Geodesic.dist_intrinsicGeodesic_le_mul g hE x v ht).trans_eq ?_
  rw [he,mul_sub,mul_one,mul_comm _ t]
  exact congrArg (· - dist x y) (div_mul_cancel₀ r hd.ne')

theorem finite_isometry_actions : FiniteActions (X ≃ᵢ X) := by
  obtain ⟨R,hR,hm⟩ := uniform_minimizing g hE
  obtain ⟨d,hd,hs⟩ := regular_radius g hE
  let r := min R (d/2)
  have hr : 0 < r := lt_min hR (half_pos hd)
  obtain ⟨C,hC,hK⟩ := detector hr (extend_segments g hE hr (min_le_left _ _) hm)
  have ha := smooth_profile hr (by linarith [show r ≤ d/2 from min_le_right _ _] : 2*r ≤ d) hs
  let K : Kernel X := {
    K := fun x y => profile r (dist x y ^ 2)
    cont := ha.continuous
    invariant := fun a x y => by rw [a.dist_eq]
    C := C
    pos := hC
    detect := hK
    mixed := smooth_mixed ha }
  exact K.expansion.finite_actions

end Motion

end Conjugacy

end Paper
end AncientKRF
end

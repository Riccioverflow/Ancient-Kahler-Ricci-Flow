import FullKRF.MotionSmooth
import DifferentialGeometry.Geometry.Geodesic.DistanceBound

/-! # Uniform neighborhoods inside local inverse branches of the exponential map -/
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
variable [FiniteDimensional ℝ E] [SigmaCompactSpace X] [CompleteSpace X]
  (g : SmoothRiemannianMetric I X) (hE : IsMetricNorm g)

include hE


variable [NeZero (Module.finrank ℝ E)]

/-- Each diagonal inverse branch contains a uniform ball of tangent vectors
for all centers sufficiently close to its base point. -/
theorem branch_tube (x : X)
    (B : Exponential.DiagonalExponential.DiagonalInverseBranch g hE x) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y,
      Real.sqrt (g.inner y v v) < r → (⟨y,v⟩ : TangentBundle I X) ∈ B.hom.source := by
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hp : e '' (e.source ∩ B.hom.source) ∈ 𝓝 (x,(0:E)) := by
    apply (e.toOpenPartialHomeomorph.isOpen_image_source_inter B.hom.open_source).mem_nhds
    refine ⟨⟨x,0⟩,⟨?_,B.zero_mem⟩,e.zeroSection ℝ hx⟩
    rwa [e.mem_source]
  obtain ⟨A,hA,U,hU,h⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨d,hd,hu⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨C,hC,hc⟩ := eventually_norm_trivializationAt_lt E (fun y : X => TangentSpace I y) x
  refine ⟨d/C,div_pos hd hC,?_⟩
  filter_upwards [hA,e.open_baseSet.mem_nhds hx,hc] with y hy he hL
  intro v hv
  have hn : ‖v‖ = Real.sqrt (g.inner y v v) := by
    have hh := hE y v
    rw [← ofReal_norm] at hh
    exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg v) (Real.sqrt_nonneg _)).mp hh
  have hl : ‖e.continuousLinearMapAt ℝ y v‖ < d := by
    refine ((e.continuousLinearMapAt ℝ y).le_opNorm v).trans_lt ?_
    exact (mul_le_mul_of_nonneg_right (le_of_lt hL) (norm_nonneg _)).trans_lt
      (by rw [hn,mul_comm]; exact (lt_div_iff₀ hC).mp hv)
  have hv' : (⟨y,v⟩ : TangentBundle I X) ∈ e.source := (e.mem_source).mpr he
  have hv'' : e (⟨y,v⟩ : TangentBundle I X) ∈ A ×ˢ U := by
    rw [e.apply_eq_prod_continuousLinearEquivAt ℝ y he v]
    refine ⟨hy,hu ?_⟩
    rw [Metric.mem_ball,dist_zero_right]
    exact (congrArg norm (congrFun (e.coe_continuousLinearEquivAt_eq he) v)).trans_lt hl
  obtain ⟨z,hz,hz'⟩ := h hv''
  exact (e.toOpenPartialHomeomorph.injOn hz.1 hv' hz') ▸ hz.2

end Motion

end Conjugacy

end Paper
end AncientKRF
end

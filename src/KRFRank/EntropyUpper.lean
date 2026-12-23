import KRFRank.RayleighDirection
import KRFRank.RayleighNormalize

/-! # Saturation of the constant test upper bound forces constant scalar curvature -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Intrinsic
open DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp

namespace AncientKRF.EntropyRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {g : SmoothRiemannianMetric I M} {τ : ℝ}

attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
local notation "Smooth" => ContMDiff I 𝓘(ℝ,ℝ) ∞

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


variable [Nonempty M]

theorem mu_le_ceiling (g : SmoothRiemannianMetric I M) (τ : ℝ) :
    muSmooth g τ ≤ (ceiling g τ : EReal) := by
  have h (x : M) : rayleigh g (fun _ => 1) x = deviation g x := by
    rw [rayleigh,gradSq,gradientFun_const]
    simp [deviation]
  obtain ⟨a,_,ha⟩ := normalized_test_bound (v := fun _ => 1) contMDiff_const
    (fun _ => zero_lt_one) g τ
  simp_rw [h] at ha
  rwa [deviation_integral,mul_zero,mul_zero,add_zero] at ha

theorem mu_lt_ceiling (ht : 0 < τ)
    (hn : ¬ ∀ x y, metricScalarAt g x = metricScalarAt g y) :
    muSmooth g τ < (ceiling g τ : EReal) := by
  obtain ⟨v,hv,hp,hi⟩ := negative_direction hn
  obtain ⟨a,ha,he⟩ := normalized_test_bound hv hp g τ
  apply lt_of_le_of_lt he
  rw [EReal.coe_lt_coe_iff]
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht (mul_neg_of_pos_of_neg ha hi))

theorem scalar_of_mu_eq (ht : 0 < τ) (he : (ceiling g τ : EReal) ≤ muSmooth g τ) :
    ∀ x y, metricScalarAt g x = metricScalarAt g y := by
  by_contra hn
  exact (mu_lt_ceiling ht hn).not_ge he

end AncientKRF.EntropyRigidity
end

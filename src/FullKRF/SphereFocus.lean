import FullKRF.SphereNearby
import FullKRF.SmithPlane
import DifferentialGeometry.Geometry.Exponential.Intrinsic.GaussLemma

/-! # Vanishing of the transverse differential at a minimizing segment between poles -/
noncomputable section
open Bundle Manifold Set Filter
open scoped ContDiff Manifold ENNReal Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace AncientKRF
namespace Paper
namespace RoundSphere
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 n) x)]
  [IsRiemannianManifold (𝓡 n) X]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X => TangentSpace (𝓡 n) x)]
  [CompactSpace X] [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
  (g : SmoothRiemannianMetric (𝓡 n) X) (hE : IsMetricNorm g)

include hE
local notation "geo" => intrinsicGeodesic g hE
local notation "En" => EuclideanSpace ℝ (Fin n)

variable {p q : X} {s : X ≃ₘ⟮𝓡 n,𝓡 n⟯ X} {R B : ℝ} (h : Pole g hE p q s R B)
include h

theorem focus {v : EuclideanSpace ℝ (Fin n)} (hv : geo p v 1 = q)
    (hl : Real.sqrt (g.inner p v v) = dist p q)
    (w : En) (hw : g.inner p v w = 0) :
    mfderiv 𝓘(ℝ, En) (𝓡 n) (fun z : En => expMapIntrinsic g hE p z) v w = 0 := by
  let f := fun z : En => expMapIntrinsic g hE p z
  let L : En →L[ℝ] En := mfderiv 𝓘(ℝ,En) (𝓡 n) f v
  change L w = 0
  by_contra hn
  have hm : MDifferentiableAt 𝓘(ℝ,En) (𝓡 n) f v := by
    by_contra h'
    apply hn
    dsimp only [L]
    rw [mfderiv_zero_of_not_mdifferentiableAt h']
    rfl
  let F := fun z : En => extChartAt (𝓡 n) (f v) (f z)
  have hd : HasFDerivAt F L v := by
    have hc := hm.hasMFDerivAt.2
    rw [show Set.range 𝓘(ℝ,En) = univ by exact Set.range_id,hasFDerivWithinAt_univ] at hc
    exact hc
  refine Smith.plane_kernel hd ?_ w ?_
  · intro U hU
    filter_upwards [nearby_hit g hE h hv hl hU] with x hx
    obtain ⟨b,hb,he⟩ := hx
    refine ⟨b,hb,congrArg (extChartAt (𝓡 n) (f v)) ?_⟩
    dsimp only [f,expMapIntrinsic_def]
    rw [intrinsicGeodesic_smul,he,hv]
  intro a b he
  have H := Exponential.Intrinsic.intrinsic_gauss g hE p v (a • v + b • w)
  have hz : mfderiv 𝓘(ℝ,En) (𝓡 n) (fun z : En => expMapIntrinsic g hE p z)
      v (a • v + b • w) = 0 := he
  rw [hz,map_zero,map_add,map_smul,map_smul,hw,smul_zero,add_zero,smul_eq_mul] at H
  have hp := dist_pos.mpr h.other.symm
  have hv' : g.inner p v v ≠ 0 := by
    intro hx
    rw [hx,Real.sqrt_zero] at hl
    exact hp.ne hl
  have ha := (mul_eq_zero.mp H.symm).resolve_right hv'
  rw [ha,zero_smul,zero_add,map_smul] at he
  exact ⟨ha,(smul_eq_zero.mp he).resolve_right hn⟩

end RoundSphere

end Paper
end AncientKRF
end

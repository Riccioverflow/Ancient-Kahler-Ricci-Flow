import FullKRF.RealModuli
import FullKRF.MotionMinimize
import DifferentialGeometry.Geometry.Geodesic.Naturality.Intrinsic

/-! # Point symmetries reverse every geodesic through their center -/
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

variable {s : X ≃ₘ⟮𝓡 n,𝓡 n⟯ X} {x : X}

theorem transport (hs : pullbackMetricCross g s = g) (p : X)
    (v : TangentSpace (𝓡 n) p) (t : ℝ) :
    s (geo p v t) = geo (s p) (mfderiv (𝓡 n) (𝓡 n) s p v) t := by
  apply Geodesic.Naturality.intrinsicGeodesic_map_of_isometry
  intro a b c
  rw [← pullbackMetricCross_inner,hs]

theorem dist_map (hs : pullbackMetricCross g s = g) (hi : Function.Involutive s)
    (x y : X) : dist (s x) (s y) = dist x y := by
  have hl (a b : X) : dist (s a) (s b) ≤ dist a b := by
    obtain ⟨v,hv,h⟩ := Conjugacy.Motion.minimizing_vector g hE a b
    change geo a v 1 = b at hv
    rw [← hv,transport g hE hs]
    have hb := Geodesic.dist_intrinsicGeodesic_le_mul g hE (s a)
      (mfderiv (𝓡 n) (𝓡 n) s a v) zero_le_one
    rw [intrinsicGeodesic_zero,sub_zero,mul_one,← pullbackMetricCross_inner,hs,h] at hb
    exact hb.trans_eq (by rw [hv])
  exact le_antisymm (hl x y) (by simpa only [hi x,hi y] using hl (s x) (s y))

theorem reflect (hx : s x = x)
    (hd : ∀ v : TangentSpace (𝓡 n) x, mfderiv (𝓡 n) (𝓡 n) s x v = -v)
    (hs : pullbackMetricCross g s = g) (v : TangentSpace (𝓡 n) x) (t : ℝ) :
    s (geo x v t) = geo x v (-t) := by
  have hv : (mfderiv (𝓡 n) (𝓡 n) s x v : En) = -v := hd v
  rw [transport g hE hs]
  change geo (s x) (show En from mfderiv (𝓡 n) (𝓡 n) s x v) t = _
  rw [hv,hx,← neg_one_smul ℝ v,intrinsicGeo_smul_apply,neg_one_mul]

theorem shift (p : X) (v : TangentSpace (𝓡 n) p) (a : ℝ) :
    ∃ w : TangentSpace (𝓡 n) (geo p v a), ∀ t, geo p v (t+a) = geo (geo p v a) w t := by
  let δ := fun t => geo p v (t+a)
  let w : En := mfderiv 𝓘(ℝ,ℝ) (𝓡 n) δ 0 1
  refine ⟨w,fun t => congrFun (isGeodesic_eq_of_initial g
    (Geodesic.Equation.isGeodesic_comp_add (intrinsicGeodesic_isGeodesic g hE p v) a)
    (intrinsicGeodesic_isGeodesic g hE (geo p v a) w)
    ((intrinsicGeodesic_continuous g hE p v).comp (continuous_add_const a))
    (intrinsicGeodesic_continuous g hE _ _) ?_ ?_) t⟩
  · rw [zero_add,intrinsicGeodesic_zero]
  · rw [intrinsicGeodesic_mfderiv_zero]

theorem reflect_at (hx : s x = x)
    (hd : ∀ v : TangentSpace (𝓡 n) x, mfderiv (𝓡 n) (𝓡 n) s x v = -v)
    (hs : pullbackMetricCross g s = g)
    (p : X) (v : TangentSpace (𝓡 n) p) (a t : ℝ) (ha : geo p v a = x) :
    s (geo p v t) = geo p v (2*a-t) := by
  subst x
  obtain ⟨w,hw⟩ := shift g hE p v a
  rw [show 2*a-t = -(t-a)+a by ring,hw,← reflect g hE hx hd hs,← hw,sub_add_cancel]

theorem dist_shift (hg : GlobalSymmetry g) (p : X) (v : TangentSpace (𝓡 n) p) (t u : ℝ) :
    dist (geo p v t) (geo p v u) = dist (geo p v (t-u)) p := by
  obtain ⟨s,hx,hi,hd,hs⟩ := hg (geo p v (t/2))
  rw [← dist_map g hE hs hi,reflect_at g hE hx hd hs p v (t/2) t rfl,
    reflect_at g hE hx hd hs p v (t/2) u rfl,mul_div_cancel₀ _ two_ne_zero,
    sub_self,intrinsicGeodesic_zero,dist_comm]

end RoundSphere

end Paper
end AncientKRF
end

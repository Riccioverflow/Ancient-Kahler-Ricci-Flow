import FullKRF.SphereSpectrum
import FullKRF.SphereFrequency
import FullKRF.ParallelSectional
import FullKRF.RealTensor

/-! # The Jacobi operator along a meridian from the sharp trace budget -/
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

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Symmetry CurvatureTrace
variable {p q : X} {s : X ≃ₘ⟮𝓡 n,𝓡 n⟯ X} {R B : ℝ} (h : Pole g hE p q s R B)
include h

set_option maxHeartbeats 2800000 in
theorem radial_formula {v : En} (hv : geo p v 1 = q)
    (hl : Real.sqrt (g.inner p v v) = dist p q)
    (hr : RealPropagation.RicNonneg g p)
    (ht : ricciTensor g p v v ≤ ((n:ℝ)-1)*Real.pi^2) :
    ∃ k : ℝ, 0 < k ∧ ∀ w : En, operator g p w v v =
      k • (g.inner p v v • w - g.inner p v w • v) := by
  let D := ricciEndo g p v v
  have hD (a b : TangentSpace (𝓡 n) p) : g.inner p (D a) b = g.inner p a (D b) := by
    dsimp only [D]
    rw [g.symm p a,jacobi_inner,jacobi_inner]
    have ha := mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g p)
    exact congrArg Neg.neg (ha.pair_swap a v b v)
  have hp := dist_pos.mpr h.other.symm
  have hn : 0 < g.inner p v v := Real.sqrt_pos.mp (hp.trans_eq hl.symm)
  let k := Real.pi^2 / g.inner p v v
  have hk : k * g.inner p v v = Real.pi^2 := div_mul_cancel₀ _ hn.ne'
  let P := ((g.inner p v).toLinearMap).smulRight (show TangentSpace (𝓡 n) p from v)
  let A := D + k • P
  have ha (w : TangentSpace (𝓡 n) p) : A w = D w + k • (g.inner p v w • (show TangentSpace (𝓡 n) p from v)) := rfl
  have hs (y z : TangentSpace (𝓡 n) p) : g.inner p (A y) z = g.inner p y (A z) := by
    rw [ha,ha,g.symm p _ z,map_add,map_add,g.symm p z (D y),hD,
      map_smul,map_smul,map_smul,map_smul,g.symm p z v,g.symm p y v]
    simp only [smul_eq_mul]
    ring
  have ht' : LinearMap.trace ℝ _ A ≤ (n:ℝ)*Real.pi^2 := by
    dsimp only [A,P,D]
    rw [map_add,map_smul,LinearMap.trace_smulRight,← ricciTensor_apply,smul_eq_mul]
    change ricciTensor g p v v + k * g.inner p v v ≤ _
    rw [hk]
    linarith
  have hA : ∀ w, A w = Real.pi^2 • w := by
    apply spectrum_scalar (G := g) (x := p) A hs _ ht'
    intro e he i c hc
    by_contra! hlt
    have h0 : g.inner p v (D (e i)) = 0 := by
      have hsk := riemannOp_metric_skew g p (e i) v v v
      rw [g.symm p _ v] at hsk
      change g.inner p v (D (e i)) + g.inner p v (D (e i)) = 0 at hsk
      linarith
    have hi : g.inner p v (e i) = 0 := by
      have hh := congrArg (g.inner p v) hc
      rw [ha,map_add,h0,zero_add,map_smul,map_smul,map_smul] at hh
      simp only [smul_eq_mul] at hh
      apply (mul_eq_zero.mp (show (Real.pi^2-c) * g.inner p v (e i) = 0 by
        rw [← hk]; linarith only [hh])).resolve_left (sub_pos.mpr hlt).ne'
    rw [ha,hi,zero_smul,smul_zero,add_zero] at hc
    have hpos := eigen_ge h.symm.parallel hr v (e i) (e.ne_zero i) c hc
    apply hlt.not_ge
    apply frequency_bound g hE h h.symm.parallel.radial hv hl e he i hi hpos
    intro j
    change g.inner p (e i) (D (e j)) = _
    rw [← hD,hc,g.symm p _ (e j),map_smul,smul_eq_mul,he]
    by_cases hij : i = j
    · subst j
      simp
    simp [hij,Ne.symm hij]
  refine ⟨k,div_pos (pow_pos Real.pi_pos 2) hn,fun w => ?_⟩
  have hw := hA w
  rw [ha,← hk,mul_smul] at hw
  rw [smul_sub]
  exact eq_sub_of_add_eq hw

end RoundSphere

end Paper
end AncientKRF
end

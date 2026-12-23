import FullKRF.PicRealNull

/-! # Real and imaginary first-slot variations of a plane with one real direction -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

omit [SigmaCompactSpace M]

theorem sec_combine (G : SmoothRiemannianMetric Iₙ M) (u v : Cx) :
    sec G u v = combine (paperRm G x) u v := by
  have hh := value_rm G u v
  rw [value_real] at hh
  rw [← neg_inj,← hh]
  simp only [combine,paperRm,metricRm04StandardAt_apply,metricRm04_apply]
  ring

theorem sec_one_real (G : SmoothRiemannianMetric Iₙ M) (p w z : Tx) :
    sec G (p,0) (w,z) = paperRm G x p w p w + paperRm G x p z p z := by
  have ha := Eternal.algebraic G x
  simp [sec_combine,combine,zero₁ ha,zero₃ ha]

theorem tilt_real (hp : PIC2 (paperRm G x)) (p w d : Tx) (r : ℝ) :
    value (metricRm04 G x) (p,0) (w,0) ≤
      2*r*paperRm G x p w d w + r^2*paperRm G x d w d w := by
  have hh := sec_nonneg hp (p + r • d,0) (w,0)
  have h := Eternal.algebraic G x
  rw [real_sec,h.add_left,h.smul_left,h.pair_swap p w,h.pair_swap d w,
    h.add_left,h.add_left,h.smul_left,h.smul_left,h.pair_swap d w p w] at hh
  rw [value_rm,real_sec]
  linarith only [hh]

theorem tilt_imaginary (hp : PIC2 (paperRm G x)) (p w z d : Tx) (r : ℝ) :
    value (metricRm04 G x) (p,0) (w,z) ≤
      2*r*(paperRm G x p z d w - paperRm G x p w d z) +
      r^2*(paperRm G x d w d w + paperRm G x d z d z) := by
  have hh := sec_nonneg hp (p,r • d) (w,z)
  have h := Eternal.algebraic G x
  have he (a b c : Tx) : paperRm G x a b (r • d) c = r * paperRm G x a b d c := by
    rw [h.pair_swap,h.smul_left,h.pair_swap d]
  simp only [sec_combine,combine,h.smul_left,he,h.pair_swap d w p z,h.pair_swap d z p w] at hh
  rw [value_rm,sec_one_real]
  linarith only [hh]


end Deform

end Isotropic

end Paper
end AncientKRF
end

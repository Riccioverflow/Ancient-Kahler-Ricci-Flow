import FullKRF.ShrinkInward
import FullKRF.PicAdvance
import FullKRF.PicEndpoint

/-! # All complex null planes of a weakly PIC₂ shrinker annihilate the curvature tensor -/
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

section
omit [SigmaCompactSpace M]

theorem Inward.null (hi : Inward G) (hp : ∀ y, PIC2 (paperRm G y))
    (hz : sec G u v = 0) (a b : Cx) :
    extendCurvature (paperRm G x) (starVec u) (starVec v) a b = 0 := by
  have hs : supports (fun _ _ _ => True) G 1 0 0 := by
    intro y z w _
    simpa only [upper,value_rm,one_mul,zero_mul,add_zero,neg_nonpos] using sec_nonneg (hp y) z w
  have hq := hi _ _ _ _ hs x u v trivial (by rw [upper,value_rm,hz]; ring)
  obtain ⟨E,he⟩ := exists_orthonormal_basis G x
  obtain ⟨z,rfl⟩ := lift_onto he u
  obtain ⟨w,rfl⟩ := lift_onto he v
  obtain ⟨p,rfl⟩ := lift_onto he a
  obtain ⟨q,rfl⟩ := lift_onto he b
  have hc : (coordinates G E).PositiveCone := by
    intro j k
    rw [← sec_lift]
    exact sec_nonneg (hp x) _ _
  have hr : (coordinates G E).reaction z w ≤ 0 := by
    rw [value_reaction he]
    unfold source at hq
    linarith only [hq]
  rw [sec_lift] at hz
  simpa only [coordinates,frame,lift_star] using Form.null_row hc hz hr p q

end

theorem shrinker_null [ConnectedSpace M] [NeZero n] {f : C^∞⟮Iₙ,M;ℝ⟯}
    (h : RicciShrinker G f) (hp : ∀ y, PIC2 (paperRm G y))
    (hz : sec G u v = 0) (a b : Cx) :
    extendCurvature (paperRm G x) (starVec u) (starVec v) a b = 0 :=
  (h.inward hp).null hp hz a b

end Deform

end Isotropic

end Paper
end AncientKRF
end

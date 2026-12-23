import FullKRF.AxisPlane
import FullKRF.PicAxisVertical

/-! # The real projection of a null plane is injective under positive real sectional curvature -/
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

open ComplexStructure
omit [SigmaCompactSpace M] [T2Space M]

theorem Balanced.coordinates (hb : Balanced G u v)
    (z : Four) (he : plane u v z = 0) : z = 0 := by
  have hr := congrArg Complex.re hb.perp
  have hi := congrArg Complex.im hb.perp
  have hf := hb.first
  have hs := hb.second
  have h (w : Cx) : bil G (starVec w) (plane u v z) = 0 := by
    rw [he]
    apply Complex.ext <;> simp [bil]
  have ru := congrArg Complex.re (h u)
  have iu := congrArg Complex.im (h u)
  have rv := congrArg Complex.re (h v)
  have iv := congrArg Complex.im (h v)
  simp [mag,bil,starVec,plane,rot,smul_eq_mul,G.symm x u.2 u.1,
    G.symm x v.2 v.1,G.symm x v.1 u.1,G.symm x v.1 u.2,G.symm x v.2 u.1,G.symm x v.2 u.2]
    at hr hi hf hs ru iu rv iv
  funext i
  change z i = 0
  fin_cases i
  · change z 0 = 0
    linear_combination ru - z 0 * hf - z 2 * hr + z 3 * hi
  · change z 1 = 0
    linear_combination iu - z 1 * hf - z 2 * hi - z 3 * hr
  · change z 2 = 0
    linear_combination rv - z 0 * hr - z 1 * hi - z 2 * hs
  · change z 3 = 0
    linear_combination iv + z 0 * hi - z 1 * hr - z 3 * hs

theorem Balanced.injective {T : Tx → Tx → Tx → Tx → ℝ} (hb : Balanced G u v)
    (h : Positive T) (hu : Paired T u v) : Function.Injective (realPart u v) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  apply hb.coordinates z
  have h₁ : (plane u v z).1 = 0 := hz
  have h₂ := ((paired_self h.alg u).plane_left (hu.swap h.alg) h.alg z).swap h.alg
  have h₃ := (hu.plane_left (paired_self h.alg v) h.alg z).swap h.alg
  have he : plane u v z = (0,(plane u v z).2) := Prod.ext h₁ rfl
  rw [he] at h₂ h₃
  exact Prod.ext h₁ (hb.no_vertical h h₂ h₃)

end Deform

end Isotropic

end Paper
end AncientKRF
end

import FullKRF.AxisRows
import FullKRF.PicDeform

/-! # Balanced planes cannot lie over a single real line -/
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

theorem Balanced.no_line (hb : Balanced G u v) (y : Tx)
    (hu : (∃ s : ℝ, s • y = u.1) ∧ (∃ s : ℝ, s • y = u.2))
    (hv : (∃ s : ℝ, s • y = v.1) ∧ (∃ s : ℝ, s • y = v.2)) : False := by
  obtain ⟨⟨a,ha⟩,⟨b,hb'⟩⟩ := hu
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := hv
  have hr := congrArg Complex.re hb.perp
  have hi := congrArg Complex.im hb.perp
  have hf := hb.first
  have hs := hb.second
  simp [mag,bil,starVec,← ha,← hb',← hc,← hd,smul_eq_mul] at hr hi hf hs
  have he : (a * (c * G.inner x y y) + b * (d * G.inner x y y))^2 +
      (a * (d * G.inner x y y) - b * (c * G.inner x y y))^2 =
      (a * (a * G.inner x y y) + b * (b * G.inner x y y)) *
      (c * (c * G.inner x y y) + d * (d * G.inner x y y)) := by ring
  rw [hf,hs,show a * (c * G.inner x y y) + b * (d * G.inner x y y) = 0 by linarith,
    show a * (d * G.inner x y y) - b * (c * G.inner x y y) = 0 by linarith] at he
  norm_num at he

theorem Balanced.no_vertical {T : Tx → Tx → Tx → Tx → ℝ} (hb : Balanced G u v)
    (h : Positive T) {y : Tx} (hu : Paired T u (0,y)) (hv : Paired T v (0,y)) : y = 0 := by
  by_contra hy
  exact hb.no_line y (hu.vertical h hy) (hv.vertical h hy)

end Deform

end Isotropic

end Paper
end AncientKRF
end

import FullKRF.PicFlowHessian

/-! # Degenerate second variation for a family of quadratics -/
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

open Harnack.Jets

theorem zero_mixed {f g q : ℝ → ℝ} {a b : ℝ}
    (hf : AtSecond f 0) (hz : f 0 = 0)
    (hg : AtSecond g a) (hd : HasDerivAt g b 0) (hq : ContinuousAt q 0)
    (hm : ∀ s r : ℝ, f s ≤ 2*r*g s + r^2*q s) : b = 0 := by
  let M := |q 0| + 1
  have hM : 0 < M := by unfold M; positivity
  have hge : q 0 < M := lt_of_le_of_lt (le_abs_self _) (lt_add_one _)
  have hi (s : ℝ) (hs : q s < M) : f s*M + g s*g s ≤ 0 := by
    have hh := (hm s (-g s/M)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hs.le (sq_nonneg _)) _)
    field_simp at hh
    linarith only [hh]
  have h₀ : g 0 = 0 := by
    have hh := hi 0 hge
    rw [hz,zero_mul,zero_add] at hh
    nlinarith
  have hs : AtSecond (fun s => f s*M + g s*g s) (2*b^2) := by
    obtain ⟨u,hu,hu'⟩ := hf
    obtain ⟨v,hv,hv'⟩ := hg
    refine ⟨fun s => u s*M + (v s*g s + g s*v s),?_,?_⟩
    · filter_upwards [hu,hv] with s hs ht
      exact (hs.mul_const M).add (ht.mul ht)
    refine ((hu'.mul_const M).add ((hv'.mul hd).add (hd.mul hv'))).congr_deriv ?_
    rw [h₀,hv.self_of_nhds.unique hd]
    ring
  have he := hs.nonpos (by
    change ∀ᶠ s in 𝓝 (0:ℝ), f s*M + g s*g s ≤ f 0*M + g 0*g 0
    rw [hz,h₀,zero_mul,zero_mul,zero_add]
    exact (hq.eventually (gt_mem_nhds hge)).mono hi)
  nlinarith


end Deform

end Isotropic

end Paper
end AncientKRF
end

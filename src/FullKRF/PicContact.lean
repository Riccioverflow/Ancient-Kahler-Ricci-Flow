import FullKRF.PicTime
import FullKRF.PicLaplacian

/-! # No first contact for a positive time barrier on the null cone -/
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

open Harnack.Jets
local notation "gₜ" => F.S.metric t

theorem weak (h : WeakPIC1 F) (ht : t ≤ 0) (hz : bil (gₜ) u u = 0)
    (ho : bil (gₜ) u v = 0) : 0 ≤ sec (gₜ) u v := by
  obtain ⟨r,hr,he⟩ := h t ht x u v (bil_zero.mp hz) (bil_zero.mp ho)
  rw [sec_cast,Complex.ofReal_inj] at he
  exact he.symm ▸ hr

variable [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    {k : ℝ → ℝ} {c : ℝ} {f : ℝ → M → ℝ}

theorem no_contact (h : WeakPIC1 F) (ht : t < 0)
    (hu : mag (gₜ) u = 1) (hv : mag (gₜ) v = 1) (hz : bil (gₜ) u u = 0)
    (hrm : rmNorm (gₜ) x ≤ L)
    (hf : ScalarJet F.S t x f c) (hf₀ : 0 ≤ f t x) (hf₁ : -(f t x)^2 / 2 ≤ c)
    (hd : HasDerivAt k (cost n (4*L) * k t) t) (hd₀ : 0 < k t) (hd₁ : k t ≤ 1)
    (hm : test (gₜ) (f t x) (k t) u v = 0)
    (hb : ∀ᶠ y in 𝓝 x, Good (gₜ) y (f t y) (k t))
    (hp : ∀ᶠ s in 𝓝[<] t, Good (F.S.metric s) x (f s x) (k s)) : False := by
  have h₁ := reaction hrm (weak h ht.le hz) hz hu hv hf₀ hd₀ hd₁ hb.self_of_nhds hm
  have h₂ := time_bound (F := F) ht hf.eqn.1 hd hz hm hp
  have h₃ := lap_bound (F.complete t ht.le) hf.reg hz hm hb
  rw [hu,hv,mul_one,mul_one] at h₂
  rw [← hf.eqn.2] at hf₁
  change -(f t x)^2 / 2 ≤ deriv (fun s => f s x) t -
    laplacian (leviCivitaConnection (gₜ)) (gₜ) (f t) x at hf₁
  have h₄ := mul_le_mul_of_nonneg_right hf₁ (sq_nonneg ‖bil (gₜ) u v‖)
  have h₅ := mul_nonneg (sq_nonneg (f t x)) (sq_nonneg ‖bil (gₜ) u v‖)
  linarith only [h₁,h₂,h₃,h₄,h₅]

end Isotropic

end Paper
end AncientKRF
end

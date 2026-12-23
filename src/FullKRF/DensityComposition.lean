import FullKRF.PowerPullback

/-! # The chain rule for signed densities on maps of equal real dimension -/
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
namespace FormPower

variable {d l : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 d) N}
    {K : TangentJ (𝓡 d) N} {f : M → N}

open DifferentialGeometry.Analysis.Integration.Measure
variable {e : M ≃ₘ⟮𝓡 n, 𝓡 d⟯ N}

variable {a : ℕ} {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin a)) Y]
    [IsManifold (𝓡 a) ∞ Y] [T2Space Y] {P : SmoothRiemannianMetric (𝓡 a) Y}
    {L : TangentJ (𝓡 a) Y} {g : N → Y}


omit [T2Space M] [T2Space N] [T2Space Y] [SigmaCompactSpace M] in
theorem density_comp (k : IsKahler G J) (h : IsKahler H K) (hn : 2*l = n) (hd : 2*l = d)
    (P : SmoothRiemannianMetric (𝓡 a) Y) (L : TangentJ (𝓡 a) Y)
    (hf : ContMDiff (𝓡 n) (𝓡 d) ∞ f) (hg : ContMDiff (𝓡 d) (𝓡 a) ∞ g) (x : M) :
    density k hn x (pull (n := n) P L (g ∘ f) x) =
      density k hn x (pull (n := n) H K f x) * density h hd (f x) (pull (n := d) P L g (f x)) := by
  let b := (form_power_frame k x hn).choose
  let D := (mfderiv (𝓡 n) (𝓡 d) f x).toLinearMap
  have he := density_eval h hd (f x) (pull (n := d) P L g (f x)) (D ∘ b)
  rw [pull,power_pull] at he
  change power (pull (n := n) P L (g ∘ f) x) l b =
    power (pull (n := n) H K f x) l b * _
  rw [pull,pull,power_pull,power_pull,mul_comm,
    mfderiv_comp x (hg.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) x)]
  exact he

end FormPower

end Paper
end AncientKRF
end

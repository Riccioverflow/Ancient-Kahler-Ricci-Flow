import FullKRF.PicEstimate
import FullKRF.PicEndpoint
import FullKRF.AncientOperator

/-! # Weak PIC₁ implies weak PIC₂ for complete ancient solutions -/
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

open Isotropic
variable [ConnectedSpace M]

/-- The sign improvement before Corollary 2.16. The bound on the curvature
in the moving cutoff is obtained on each compact slab separately. -/
theorem WeakPIC1.pic2 (h : WeakPIC1 F) : WeakPIC2 F := by
  by_cases hd : n ≤ 3
  · exact weakPIC2_le_three F hd
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  apply through_zero
  intro t ht x
  rw [pic2_iff]
  intro u v hz
  let f := fun δ : ℝ => test (F.S.metric t) δ δ u v
  have hc : Continuous f := by unfold f test; fun_prop
  have h₁ : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have h₂ : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ≤ 1 := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 ≤ f δ := by
    filter_upwards [h₁,h₂] with δ hp hq
    let a := t - 4 / δ
    have ha : a < t := sub_lt_self _ (by positivity)
    obtain ⟨W,U,hw⟩ := Orthogonal.window_exists F x a ht
    have hb := center_estimate h hw ha ht hp hq
    have eq : 4 / (t-a) = δ := by
      unfold a
      rw [sub_sub_cancel]
      field_simp
    rw [eq] at hb
    exact hb u v hz
  have hp : 0 ≤ f 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
    hc.continuousAt.continuousWithinAt.tendsto he
  simpa only [f,test,zero_mul,add_zero] using hp

theorem WeakPIC1.realKappa (h : WeakPIC1 F) (hi : F.IsTypeI) (hn : F.Noncollapsed κ) :
    RealKappa F κ :=
  realKappa_of_typeI h.pic2 hi hn

end Paper
end AncientKRF
end

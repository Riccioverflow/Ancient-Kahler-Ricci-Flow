import FullKRF.HomotopyIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Constancy from testing smooth arcs in a manifold without boundary -/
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

omit [SigmaCompactSpace M] [T2Space M]

theorem nearby_arc (p : M) :
    ∀ᶠ q in 𝓝 p, ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ ∧ γ 0 = p ∧ γ 1 = q := by
  let e := chartAt (EuclideanSpace ℝ (Fin n)) p
  have hp : p ∈ e.source := mem_chart_source _ _
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hp))
  filter_upwards [e.open_source.mem_nhds hp,
    (e.continuousAt hp).preimage_mem_nhds (Metric.ball_mem_nhds (e p) hr)] with q hq hq'
  let c := fun t => (1 - Real.smoothTransition t) • e p + Real.smoothTransition t • e q
  have hc : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ c := by
    apply contMDiff_iff_contDiff.mpr
    unfold c
    fun_prop
  have ht (t) : c t ∈ e.target :=
    hs ((convex_ball (e p) r) (Metric.mem_ball_self hr) hq'
      (sub_nonneg.mpr (Real.smoothTransition.le_one t)) (Real.smoothTransition.nonneg t)
      (sub_add_cancel _ _))
  refine ⟨e.symm ∘ c,?_,?_,?_⟩
  · have hd : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart_symm
    exact fun t => (hd.contMDiffAt (e.open_target.mem_nhds (ht t))).comp t (hc t)
  · simp [c,Real.smoothTransition.zero,e.left_inv hp]
  · simp [c,Real.smoothTransition.one,e.left_inv hq]

theorem constant_on_arcs [PreconnectedSpace M] (P : M → ℝ)
    (hc : ∀ γ : ℝ → M, ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ → P (γ 0) = P (γ 1)) (p q : M) :
    P p = P q := by
  have hl : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq P).mpr fun x => ?_
    filter_upwards [nearby_arc (n := n) x] with y hy
    obtain ⟨γ,hγ,hx,hy⟩ := hy
    rw [← hx,← hy,hc γ hγ]
  exact hl.apply_eq_of_preconnectedSpace p q

end Paper
end AncientKRF
end

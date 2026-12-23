import FullKRF.RealUnit
import KRFProduct.Combine
import FullKRF.RealPull
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialSplitting
import DifferentialGeometry.Geometry.Metric.Pullback.ProductReal

/-! # A real line with centred potential and a weakly PIC₂ shrinking factor -/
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
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open Product DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
attribute [local instance] LineSplit.topology LineSplit.charted LineSplit.smooth
  LineSplit.t2 LineSplit.sigma LineSplit.simply
variable [SimplyConnectedSpace M] {f : C^∞⟮𝓡 n,M;ℝ⟯}

theorem RicciShrinker.split (h : RicciShrinker G f)
    (hp : ∀ x, PIC2 (paperRm G x)) (hn : ¬ CompactSpace M)
    {d : ℕ} (hd : n = d + 1) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) N)
      (_ : IsManifold (𝓡 d) ∞ N) (_ : T2Space N) (_ : SigmaCompactSpace N)
      (_ : SimplyConnectedSpace N) (g : SmoothRiemannianMetric (𝓡 d) N)
      (ψ : C^∞⟮𝓡 d,N;ℝ⟯) (e : (N × ℝ) ≃ₘ⟮(𝓡 d).prod 𝓘(ℝ,ℝ),𝓡 n⟯ M),
      RicciShrinker g ψ ∧ (∀ x, PIC2 (paperRm g x)) ∧
      pullbackMetricCross G e = g.prod euclideanMetric ∧
      ∀ p, f (e p) = ψ p.1 + p.2 ^ 2 / 4 := by
  obtain ⟨X,⟨S⟩⟩ := h.line_factor hp hn hd
  let L : MorseModel d ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [MorseModel])
  let _ := linearRechart (M := S.N) L
  have : IsManifold (𝓡 d) ∞ S.N := linearRechart_isManifold (M := S.N) L ∞
  let Φ : S.N ≃ₘ⟮𝓘(ℝ,MorseModel d),𝓡 d⟯ S.N := linearRechartDiffeomorph L ∞
  let g := pullbackMetricCross (S.h 0) Φ.symm
  let D := Product.combine S.F Φ.symm
  have hi : pullbackMetricCross G D = g.prod euclideanMetric :=
    Product.combine_iso S.F Φ.symm (S.iso 0) rfl
  have hu := h.pull_model D hp
  rw [hi] at hu
  obtain ⟨s₀,ψ,hψ,hf⟩ :=
    normalizedGradientRicciSoliton_prod_real_line_potential_splitting hu.1
  let t := (Diffeomorph.refl (𝓡 d) S.N ∞).prodCongr
    (DifferentialGeometry.Topology.translateDiffeomorph s₀)
  refine ⟨S.N,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,g,ψ,t.trans D,⟨hf.1,hf.2.1,hf.2.2⟩,
    fun x => PIC2.line_restrict x (hu.2 _),?_,?_⟩
  · rw [← pullbackMetricCross_trans,hi]
    exact pullbackMetricCross_prod_real_translation _ _
  · intro p
    have he := hψ (t p)
    change f (D (t p)) = ψ p.1 + 1 / 4 * (p.2 + s₀ - s₀) ^ 2 at he
    change f (D (t p)) = _
    rw [he,add_sub_cancel_right]
    ring

end Paper
end AncientKRF
end

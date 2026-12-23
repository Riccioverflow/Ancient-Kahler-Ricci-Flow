import FullKRF.CompactShrink
import FullKRF.RealCoordinates

/-! # Splitting off the full Euclidean factor, including the potential -/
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
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

omit [SigmaCompactSpace M] [T2Space M] in
theorem ShrinkSplitting.add_line {d : ℕ} {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] [T2Space N]
    {g : SmoothRiemannianMetric (𝓡 d) N} {ψ : C^∞⟮𝓡 d,N;ℝ⟯}
    (S : ShrinkSplitting g ψ) (hd : n = d + 1)
    (e : (N × ℝ) ≃ₘ⟮(𝓡 d).prod 𝓘(ℝ,ℝ),𝓡 n⟯ M)
    (hg : pullbackMetricCross G e = g.prod euclideanMetric)
    (hf : ∀ p, f (e p) = ψ p.1 + p.2 ^ 2 / 4) :
    Nonempty (ShrinkSplitting G f) := by
  obtain ⟨D,hi,hn⟩ := join_E S.C.g S.m
  have hdim := S.dim
  refine ⟨⟨S.k,S.m+1,by omega,S.C,D.trans (Product.combine e S.iso),?_,?_⟩⟩
  · rw [← pullbackMetricCross_trans,Product.combine_iso e S.iso hg S.metric]
    exact hi
  · intro p
    change f (e (S.iso (D p).1,(D p).2)) = S.C.ψ p.1 + ‖p.2‖ ^ 2 / 4
    rw [hf]
    change ψ (S.iso (D p).1) + (D p).2 ^ 2 / 4 = _
    rw [S.potential,(hn p).1,(hn p).2]
    ring

theorem RicciShrinker.splitting [SimplyConnectedSpace M] (h : RicciShrinker G f)
    (hp : ∀ x, PIC2 (paperRm G x)) : Nonempty (ShrinkSplitting G f) := by
  induction n using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    by_cases hc : CompactSpace M
    · exact h.zero_factor hp
    have hn : n ≠ 0 := by
      intro hz
      let : Subsingleton M := singleton_of_dim_zero hz
      exact hc inferInstance
    obtain ⟨N,_,_,_,_,_,_,g,ψ,e,hs,hp',hg,hf⟩ :=
      h.split hp hc (d := n-1) (by omega)
    obtain ⟨S⟩ := ih (n-1) (by omega) hs hp'
    exact S.add_line (by omega) e hg hf

end Paper
end AncientKRF
end

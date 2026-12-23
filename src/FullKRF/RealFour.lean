import FullKRF.RealTransfer
import FullKRF.RealNormalization
import FullKRF.RealThree

/-! # From compact classification to the noncompact four-dimensional case of Lemma 2.3 -/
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
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

omit [SigmaCompactSpace M] [T2Space M] in
theorem ShrinkCover.classify (P : ShrinkCover G f)
    (hc : Nonempty (RealPresentation P.C.g)) :
    ∃ Q : RealPresentation G, Q.k = P.k ∧ Centered Q f := by
  obtain ⟨A⟩ := hc
  obtain ⟨hs,he⟩ := A.compact_factor
  exact ⟨P.toPresentation hs he,rfl,P.centered hs he⟩

omit [SigmaCompactSpace M] [T2Space M] in
theorem ShrinkCover.classify_low (P : ShrinkCover G f) (hd : P.k ≤ 3) :
    ∃ Q : RealPresentation G, Q.k = P.k ∧ Centered Q f :=
  P.classify (lemma_2_3_le_three P.C.soliton hd)

variable [ConnectedSpace M]

theorem lemma_2_3_centered_low (h : RicciShrinker G f)
    (hp : ∀ x, PIC2 (paperRm G x)) (hd : n ≤ 3) :
    ∃ Q : RealPresentation G, Centered Q f := by
  obtain ⟨P⟩ := h.cover_splitting hp
  have hdim := P.dim
  obtain ⟨Q,_,he⟩ := P.classify_low (by omega)
  exact ⟨Q,he⟩

theorem lemma_2_3_noncompact_le_four (h : RicciShrinker G f)
    (hp : ∀ x, PIC2 (paperRm G x)) (hn : ¬ CompactSpace M) (hd : n ≤ 4) :
    ∃ Q : RealPresentation G, Q.k < n ∧ Centered Q f := by
  obtain ⟨P⟩ := h.cover_splitting hp
  have hk := P.k_lt hn
  obtain ⟨Q,hQ,he⟩ := P.classify_low (by omega)
  exact ⟨Q,hQ.trans_lt hk,he⟩

end Paper
end AncientKRF
end

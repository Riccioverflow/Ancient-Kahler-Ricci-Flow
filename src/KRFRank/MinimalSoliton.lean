import KRFRank.CompactReduction
import KRFRank.SolitonReduction

/-! # In the least dimension of compact failure, a shrinking soliton already fails -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable [ConnectedSpace M]


open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton

theorem Backward.SolitonFailure.compact_failure (h : SolitonFailure.{u} n) :
    CompactFailure.{u} n := by
  obtain ⟨a,B,hc,t,ht,_,_,_,_,_,hp⟩ := h
  exact ⟨a,B,hc,fun hB => hp (hB.parallel ht.le)⟩

theorem CompactFailure.minimal_soliton (h : CompactFailure.{u} n) :
    ∃ (d : ℕ) (a : ℝ) (B : RicciFactor.{u} d a), 6 ≤ d ∧ d ≤ n ∧ Even d ∧
      CompactSpace B.N ∧ ¬ Classification B.flow B.complex ∧
      (∀ i < d, ¬ CompactFailure.{u} i) ∧
      (∀ s ≤ 0, NoCompactSplit (B.flow.S.metric s)) ∧
      ∃ t < (0:ℝ), ∃ σ > (0:ℝ), ∃ f : C^∞⟮𝓡 d,B.N;ℝ⟯,
        gradientRicciSoliton (B.flow.S.metric t) f σ ∧
        hamiltonNormalized (B.flow.S.metric t) f σ ∧
        ¬ ParallelCurvature (B.flow.S.metric t) := by
  obtain ⟨d,_,A,h6,hd,he,hc,hf,hmin,hs⟩ := h.minimal
  let : CompactSpace A.N := hc
  obtain ⟨a,B,hc',t,ht,σ,hσ,f,hg,hn,hp⟩ := soliton_failure A.solution hf hs
  have hf' : ¬ Classification B.flow B.complex := fun hg' => hp (hg'.parallel ht.le)
  exact ⟨d,a,B,h6,hd,he,hc',hf',hmin,B.solution.no_compact_split hf' hmin,t,ht,σ,hσ,f,hg,hn,hp⟩

theorem compact_failure_iff_soliton :
    (∃ d ≤ n, CompactFailure.{u} d) ↔ (∃ d ≤ n, SolitonFailure.{u} d) := by
  constructor
  · rintro ⟨k,hk,h⟩
    obtain ⟨d,a,B,_,hd,_,hc,_,_,_,hs⟩ := h.minimal_soliton
    exact ⟨d,hd.trans hk,a,B,hc,hs⟩
  rintro ⟨d,hd,h⟩
  exact ⟨d,hd,h.compact_failure⟩

theorem AncientFlow.KappaSolution.theorem_3_3_of_no_potential_six [CompactSpace M]
    (h : F.KappaSolution J κ) (hd : n = 6) {t : ℝ} (ht : t ≤ 0)
    (hp : ¬ MeanPotential (F.S.metric t) J) : Classification F J := by
  let : NeZero n := ⟨by omega⟩
  let : SimplyConnectedSpace M := h.simply_of_compact
  apply h.theorem_3_3_of_split_six hd ht
  exact fun hn => hp (hn.mean_potential (h.kahler t ht) (h.bk t ht))

theorem AncientFlow.KappaSolution.theorem_3_3_of_scalar_non_einstein_six [CompactSpace M]
    (h : F.KappaSolution J κ) (hd : n = 6) {t : ℝ} (ht : t ≤ 0)
    (hr : ∀ x y, F.S.scalar t x = F.S.scalar t y)
    (he : ¬ ∃ c, Einstein (F.S.metric t) c) : Classification F J := by
  let : NeZero n := ⟨by omega⟩
  let : SimplyConnectedSpace M := h.simply_of_compact
  apply h.theorem_3_3_of_split_six hd ht
  exact fun hn => he (hn.einstein (h.kahler t ht) (h.bk t ht) hr)

end AncientKRF
end

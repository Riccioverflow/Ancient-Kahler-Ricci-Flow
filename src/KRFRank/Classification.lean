import KRFRank.Cover
import KRFRank.Descent
import KRFRank.Surface

/-! # Theorem 3.3 at low Ricci rank in arbitrary ambient dimension -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply

/-- A strong form of the desired classification. In the flat branch the compact
factor is a point. In the other branch the compact factor is itself a κ'-solution
and the same holomorphic isometry works at every time, including time zero. -/
def Classification (F : AncientFlow (𝓡 n) M) (J : TangentJ (𝓡 n) M) : Prop :=
  (∀ p, ComplexEuclidean F J p) ∨
    (SimplyConnectedSpace M ∧ ∃ (d k : ℕ) (c : ℝ) (B : RicciFactor.{u} d c),
      0 < d ∧ n = d + 2*k ∧ CompactHermitianSymmetric B.flow B.complex ∧ Product.Models B k F J)

/-- The first factor of a counterexample has real dimension at least four.
Its noncollapsing constant and its dimension are both determined. -/
theorem AncientFlow.KappaSolution.classification_or_factor (h : F.KappaSolution J κ) :
    Classification F J ∨
      ∃ (d k : ℕ) (c : ℝ) (B : RicciFactor.{u} d c), n = d + 2*k ∧ Even d ∧
        4 ≤ d ∧ c = κ / 4^k ∧ (∀ t ≤ 0, ∀ p, ricciRank (F.S.metric t) p = d) ∧
        ¬ CompactHermitianSymmetric B.flow B.complex := by
  let : Inhabited M := ⟨Classical.arbitrary M⟩
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := Comparison.Volume.secondCountableTopology_of_sigmaCompact (𝓡 n)
  obtain ⟨d,k,c,B,he,hd,hc,hr,hm⟩ := h.cover_model
  by_cases hz : d = 0
  · exact Or.inl (Or.inl (h.flat_model (fun t ht p =>
      scalar_zero_of_rank_zero p ((hr t ht p).trans hz))))
  by_cases hb : CompactHermitianSymmetric B.flow B.complex
  · let : CompactSpace B.N := hb.1
    obtain ⟨hs,hdesc⟩ := h.descend_compact_factor B hm
    exact Or.inl (Or.inr ⟨hs,d,k,c,B,Nat.pos_of_ne_zero hz,he,hb,hdesc⟩)
  · have h2 : d ≠ 2 := fun e => hb (B.surface e).1
    refine Or.inr ⟨d,k,c,B,he,hd,?_,hc,hr,hb⟩
    obtain ⟨a,ha⟩ := hd
    omega

/-- A single low-rank observation fixes the model in every dimension. -/
theorem AncientFlow.KappaSolution.theorem_3_3_of_rank_lt_four (h : F.KappaSolution J κ)
    {t : ℝ} (ht : t ≤ 0) {p : M} (hr : ricciRank (F.S.metric t) p < 4) :
    Classification F J := by
  rcases h.classification_or_factor with yes | ⟨d,_,_,_,_,_,hd,_,he,_⟩
  · exact yes
  · exact False.elim (hr.not_ge (hd.trans_eq (he t ht p).symm))

end AncientKRF
end

import KRFRank.RankCompact

/-! # Theorem 3.3 for noncompact κ-solutions of complex dimension at most two -/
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


open TwoPlanes Backward


open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Metric.TensorInner

/-- One fixed identification throughout the given ancient interval. -/
def Surface.ShrinkingRound (F : AncientFlow (𝓡 n) M) : Prop :=
  ∃ T > (0:ℝ), ∃ e : Surface.TwoSphere ≃ₘ⟮𝓡 2,𝓡 n⟯ M,
    ∀ t ≤ 0, ∀ x v w,
      (F.S.metric t).inner (e x) (mfderiv (𝓡 2) (𝓡 n) e x v) (mfderiv (𝓡 2) (𝓡 n) e x w) =
        (2 * (T-t)) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x v w

theorem Product.RicciFactor.round_two (B : RicciFactor.{u} 2 κ) :
    Surface.ShrinkingRound B.flow := by
  rcases B.solution.flat_or_positive with hf | ⟨t,ht,z,_,hz⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty B.N)
    exact (B.nonflat (by decide) x (hf x)).elim
  exact (Surface.round B.solution rfl ht hz).2.2.2.2

/-- The nonflat branch in low dimension is precisely a shrinking round
complex curve times one complex line on the original manifold. -/
theorem AncientFlow.KappaSolution.flat_or_round_line (h : F.KappaSolution J κ)
    (hn : ¬CompactSpace M) (hd : n < 6) :
    (∀ p, ComplexEuclidean F J p) ∨
    (n = 4 ∧ SimplyConnectedSpace M ∧ ∃ B : RicciFactor.{u} 2 (κ / 4),
      CompactHermitianSymmetric B.flow B.complex ∧ Surface.ShrinkingRound B.flow ∧
      Product.Models B 1 F J) := by
  let : Inhabited M := ⟨Classical.arbitrary M⟩
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := Comparison.Volume.secondCountableTopology_of_sigmaCompact (𝓡 n)

  obtain ⟨d,k,c,B,he,hd',hc,hr,hm⟩ := h.cover_model
  let : CompactSpace B.N := B.compact_small hd' (by omega)
  obtain ⟨hsc,hdesc⟩ := h.descend_compact_factor B hm
  have hk : k ≠ 0 := by
    rintro rfl
    exact hn hdesc.compact_zero
  by_cases hz : d = 0
  · exact Or.inl (h.flat_model (fun t ht p =>
      scalar_zero_of_rank_zero p ((hr t ht p).trans hz)))
  have h₂ : d = 2 := by obtain ⟨a,ha⟩ := hd'; omega
  have h₁ : k = 1 := by omega
  have h₄ : n = 4 := by omega
  subst h₂ h₁
  rw [pow_one] at hc
  subst hc
  exact Or.inr ⟨h₄,hsc,B,(B.surface rfl).1,B.round_two,hdesc⟩

theorem AncientFlow.KappaSolution.theorem_3_3_noncompact_small (h : F.KappaSolution J κ)
    (hn : ¬CompactSpace M) (hd : n < 6) : Classification F J := by
  rcases h.flat_or_round_line hn hd with flat | ⟨he,hsc,B,hB,_,hm⟩
  · exact Or.inl flat
  exact Or.inr ⟨hsc,2,1,κ / 4,B,by decide,he,hB,hm⟩

end AncientKRF
end

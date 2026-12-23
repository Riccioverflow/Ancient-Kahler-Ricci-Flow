import KRFCover.Growth
import KRFPast.EveryDimension
import KRFPropagation.Scaled
import KRFWhole.Flat

/-! # Finiteness of the fundamental group from the original κ-solution hypotheses -/

noncomputable section
open Bundle Manifold Set
open scoped Manifold Topology ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Topology.Covering
namespace AncientKRF
open Cover Reduced Factor
set_option maxHeartbeats 2000000

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

/-- Every finite set of deck transformations is bounded in cardinality by
a constant independent of the set. No product decomposition is required. -/
theorem AncientFlow.KappaSolution.finite_pi_one (h : F.KappaSolution J κ) (p : M) :
    Finite (FundamentalGroup M p) := by
  classical
  rcases h.flat_or_positive with hf | ⟨t,_,z,_,hz⟩
  · obtain ⟨m,_,e,_⟩ := hf p
    let : SimplyConnectedSpace M := e.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
    infer_instance
  let : Inhabited M := ⟨p⟩
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := secondCountableTopology_of_sigmaCompact (𝓡 n)
  obtain ⟨K,hK,k⟩ := Propagation.cap_of_decay h.typeI
  have hd := nonsmall hz
  have hκ := (h.nc 0 le_rfl).1
  let L := unitVol n * (2 + distortion n K * K)^n
  obtain ⟨m,hm⟩ := exists_nat_gt (L/κ)
  by_contra hn
  let : Infinite (FundamentalGroup M p) := ⟨hn⟩
  obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq (FundamentalGroup M p) m
  have hc := card_bound h hd k hK s
  rw [finrank_euclideanSpace_fin,hs] at hc
  exact (not_lt_of_ge hc) ((div_lt_iff₀ hκ).mp hm)

theorem AncientFlow.KappaSolution.deck_finite_order (h : F.KappaSolution J κ)
    {p : M} (a : FundamentalGroup M p) : ∃ d : ℕ, 0 < d ∧ a^d = 1 := by
  let := h.finite_pi_one p
  exact (isOfFinOrder_of_finite a).exists_pow_eq_one

end AncientKRF
end

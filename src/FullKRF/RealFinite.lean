import FullKRF.RealDeck
import FullKRF.ShrinkOrder

/-! # Finiteness for real Type-I κ-solutions, including the flat case -/
noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold Topology ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

namespace AncientKRF.RealDeck
open Cover
open Factor
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M]
  [Inhabited M] [SecondCountableTopology M]
open Harnack.Height Reduced
open DifferentialGeometry.Geometry.Metric.SolutionBasic

variable [CompleteSpace E]
  {F : AncientFlow I M} [BoundarylessManifold I M] {κ K : ℝ}


open DifferentialGeometry.Geometry.Curvature
theorem flat_bound (h : RealControl F) (nc : F.Noncollapsed κ) (hd : 0 < Module.finrank ℝ E)
    (hf : ∀ x, metricRm04At (F.S.metric 0) x = 0)
    (s : Finset (FundamentalGroup M (default : M))) :
    (s.card : ℝ) * κ ≤ unitVol (Module.finrank ℝ E) *
      2 ^ Module.finrank ℝ E := by
  let n := Module.finrank ℝ E
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : IsManifold I 1 (UniversalCover M) :=
    IsManifold.of_le (I := I) (n := ∞) (by decide)
  let : T2Space (TangentBundle I (UniversalCover M)) := inferInstance
  let x : UniversalCover M := basePoint
  let d (a : FundamentalGroup M (default : M)) := radius F.lifted.S x 0 (a • x)
  obtain ⟨C,hC⟩ := (s.finite_toSet.image d).bddAbove
  let r := max C 0 + 1
  have hr : 0 < r := by unfold r; positivity
  have hu (a) (ha : a ∈ s) : d a < r :=
    (hC (mem_image_of_mem d ha)).trans_lt
      ((le_max_left C 0).trans_lt (lt_add_of_pos_right _ zero_lt_one))
  let t := (0:ℝ)
  have ht : t ≤ 0 := le_rfl
  have hp := packing (F.S.metric t) x s hr.le hr.le (fun a ha => by
    rw [Comparison.Volume.mem_riemannianBallOf_iff_toReal_riemannianEDistOf_lt]
    exact hu a ha)
  have hlow := (nc t ht).2 (proj x) r hr (fun y _ =>
    (metricScalarAt_eq_zero_of_metricRm04At_eq_zero _ _ (hf y)).trans_le (by positivity))
  have hl := control_lifted h
  have hupper := bishop (F.lifted.S.metric t) (F.lifted.complete t ht)
    (by
      intro z v
      rw [zero_mul,← metricRicciAt_apply_eq_ricciTensor]
      exact hl.nonneg _ ht z v) x (add_pos hr hr)
  have H := (mul_le_mul_right hlow (s.card : ℝ≥0∞)).trans (hp.trans hupper)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (nc t ht).1.le,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal (mul_nonneg (unitVol_pos _).le (by positivity))] at hreal
  rw [show r+r = 2*r by ring,mul_pow,← mul_assoc,← mul_assoc] at hreal
  exact le_of_mul_le_mul_right hreal (pow_pos hr _)

end AncientKRF.RealDeck
end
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
open Factor Reduced RealDeck DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Topology.Covering

theorem RealKappa.finite_pi_one [ConnectedSpace M]
    (h : RealKappa F κ) (hi : F.IsTypeI) (p : M) : Finite (FundamentalGroup M p) := by
  by_cases hn : n = 0
  · let : Subsingleton M := singleton_of_dim_zero hn
    let : SimplyConnectedSpace M := inferInstance
    infer_instance
  let : Inhabited M := ⟨p⟩
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := secondCountableTopology_of_sigmaCompact (𝓡 n)
  have hc : RealControl F := ⟨h.pic.nonneg,h.bounded⟩
  have hκ := (h.nc 0 le_rfl).1
  have hu : ∃ L : ℝ, ∀ s : Finset (FundamentalGroup M p), (s.card : ℝ) * κ ≤ L := by
    by_cases hf : Nonflat F
    · obtain ⟨K,hK,k⟩ := Propagation.cap_of_decay hi
      exact ⟨_, fun s => card_bound hc h.nc
        (by rw [finrank_euclideanSpace_fin]; exact hf.two_le) k hK s⟩
    · exact ⟨_, fun s => flat_bound hc h.nc (by rw [finrank_euclideanSpace_fin]; omega)
        (fun x => Classical.byContradiction fun hx => hf ⟨0,le_rfl,x,hx⟩) s⟩
  obtain ⟨L,hL⟩ := hu
  obtain ⟨k,hk⟩ := exists_nat_gt (L/κ)
  by_contra hbad
  let : Infinite (FundamentalGroup M p) := ⟨hbad⟩
  obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq (FundamentalGroup M p) k
  have he := hL s
  rw [hs] at he
  exact ((div_lt_iff₀ hκ).mp hk).not_ge he

open Function DifferentialGeometry.Topology.Covering.UniversalCover
variable [ConnectedSpace M] [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M]
  [Inhabited M]

include n in
omit [SigmaCompactSpace M] [T2Space M] in
/-- The projection is proper even if the base is noncompact. -/
theorem proper_projection [Finite (FundamentalGroup M (default : M))] :
    IsProperMap (proj : UniversalCover M → M) := by
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  have hs : Surjective (proj : UniversalCover M → M) :=
    DifferentialGeometry.Topology.universalCover_proj_surjective_of_pathConnected
  have hc := (proj_contMDiff (I := 𝓡 n) (M := M)).continuous
  have hq := (proj_localDiffeo (I := 𝓡 n) (M := M)).isOpenMap.isQuotientMap hc hs
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hc,?_,?_⟩
  · intro s hsc
    apply hq.isCoinducing.isClosed_preimage.mp
    have he : proj ⁻¹' (proj '' s) = ⋃ a : FundamentalGroup M (default : M),
        (fun p : UniversalCover M => a • p) ⁻¹' s := by
      ext x
      constructor
      · rintro ⟨y,hy,he⟩
        obtain ⟨a,ha⟩ := (proj_eq_iff_smul x y).mp he.symm
        exact mem_iUnion.mpr ⟨a,show a • x ∈ s by rwa [ha]⟩
      · intro hx
        obtain ⟨a,ha⟩ := mem_iUnion.mp hx
        exact ⟨a • x,ha,proj_deckAct a x⟩
    rw [he]
    exact isClosed_iUnion_of_finite fun a =>
      hsc.preimage (deckAct_contMDiff (I := 𝓡 n) a).continuous
  · intro y
    obtain ⟨x,rfl⟩ := hs y
    apply Set.Finite.isCompact
    apply (Set.finite_range fun a : FundamentalGroup M (default : M) => a • x).subset
    intro z hz
    exact (proj_eq_iff_smul x z).mp (show proj z = proj x from hz).symm

theorem RealKappa.compact_cover [CompactSpace M] (h : RealKappa F κ) (hi : F.IsTypeI) :
    CompactSpace (UniversalCover M) := by
  let := h.finite_pi_one hi (default : M)
  exact ⟨(proper_projection (n := n) (M := M)).isCompact_preimage isCompact_univ⟩

end Paper
end AncientKRF
end

import KRFCover.Finite
import Mathlib.Topology.Maps.Proper.Basic

/-! # Compact κ-solutions have compact universal covers -/
noncomputable section
open Bundle Manifold Function
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF.Cover
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

open Set

/-- The projection is proper even if the base is noncompact. -/
theorem proper_projection (h : F.KappaSolution J κ) :
    IsProperMap (proj : UniversalCover M → M) := by
  let := h.finite_pi_one (default : M)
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

theorem compact_cover [CompactSpace M] (h : F.KappaSolution J κ) :
    CompactSpace (UniversalCover M) :=
  ⟨(proper_projection h).isCompact_preimage isCompact_univ⟩

end AncientKRF.Cover
end

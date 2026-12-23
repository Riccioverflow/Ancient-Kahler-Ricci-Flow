import KRFRank.SurfaceKappa
import KRFRank.SurfaceScalar

/-! # Classification in the presence of a product-type point on a complex surface -/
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



open TwoPlanes Factor Rectangles
local notation "I₄" => ModelWithCorners.prod (𝓡 2) (𝓡 2)

attribute [local instance] CompactSurface.topology CompactSurface.charted CompactSurface.smooth
  CompactSurface.t2 CompactSurface.sigma CompactSurface.connected CompactSurface.compact

open Backward Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality
variable {A B : CompactSurface.{u}}


theorem AncientFlow.KappaSolution.round_pair_past_four [CompactSpace M]
    (h : F.KappaSolution J κ) (hd : n = 4) {b : ℝ} (hb : b < 0) {p : M}
    (hp : ∃ e, ProductAt (F.S.metric b) J p e) :
    ∃ (s : ℝ) (_ : s ≤ b) (hs : s ≤ 0) (A B : CompactSurface.{u}),
      SurfaceFactors (F.endingAt hs) J A B ∧
      (CompactHermitianSymmetric A.flow A.complex ∧ Surface.ShrinkingRound A.flow) ∧
      (CompactHermitianSymmetric B.flow B.complex ∧ Surface.ShrinkingRound B.flow) := by
  obtain ⟨s,hsb,hs,A,B,_,he,_,hA,hB⟩ := h.kappa_surfaces_four hd hb hp
  exact ⟨s,hsb,hs,A,B,he,CompactSurface.round hA,CompactSurface.round hB⟩

theorem AncientFlow.KappaSolution.theorem_3_3_of_product_four
    (h : F.KappaSolution J κ) (hd : n = 4) {b : ℝ} (hb : b < 0) {p : M}
    (hp : ∃ e, ProductAt (F.S.metric b) J p e) :
    Classification F J := by
  by_cases hc : CompactSpace M
  · obtain ⟨s,_,hs,A,B,he,⟨hA,_⟩,hB,_⟩ := h.round_pair_past_four hd hb hp
    apply (h.classification_iff_scalar_past_four hd hb hp).mpr
    intro t ht
    refine ⟨s+t,add_le_of_nonpos_left hs,fun x => ?_⟩
    exact he.zero_gradient hA hB t ht x
  exact h.theorem_3_3_noncompact_small hc (by omega)

theorem AncientFlow.KappaSolution.theorem_3_3_of_zero_section_four
    (h : F.KappaSolution J κ) (hd : n = 4) {b : ℝ} (hb : b < 0) {p : M}
    {v w : TangentSpace (𝓡 n) p} (hv : (F.S.metric b).inner p v v = 1)
    (hw : (F.S.metric b).inner p w w = 1) (ho : (F.S.metric b).inner p v w = 0)
    (hz : paperRm (F.S.metric b) p v w v w = 0) :
    Classification F J := by
  apply h.theorem_3_3_of_product_four hd hb (p := p)
  apply (h.product_iff_section_four hd hb p).mpr
  intro h'
  exact (h' v w hv hw ho).ne' hz

end AncientKRF
end

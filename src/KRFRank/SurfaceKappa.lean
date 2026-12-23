import KRFRank.SurfaceFactors
import KRFRank.FactorPinch
import KRFRank.FactorRadius
import KRFRank.Pinching
import KRFFactor.Flat

/-! # Pinching on sufficiently early compact slices supplies noncollapse on both surfaces -/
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


omit [ConnectedSpace M] in
theorem SurfaceFactors.kappa (hs : SurfaceFactors F J A B) (h : F.KappaSolution J κ)
    {a : ℝ} (ha : 0 < a)
    (hp : ∀ t ≤ 0, ∀ x v, a * F.S.scalar t x * (F.S.metric t).inner x v v ≤
      ricciTensor (F.S.metric t) x v v) :
    ∃ d > (0:ℝ), A.flow.KappaSolution A.complex d ∧ B.flow.KappaSolution B.complex d := by
  obtain ⟨e,_,he⟩ := hs
  let δ := min 1 (Real.sqrt (2*a))
  have hd : 0 < δ := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  have hd' : δ^2 ≤ 2*a :=
    (pow_le_pow_left₀ hd.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
  let d := κ / unitVol 2 * δ^2
  let : IsManifold (𝓡 2) 1 A.N := IsManifold.of_le (I := 𝓡 2) (n := ∞) (by decide)
  let : IsManifold (𝓡 2) 1 B.N := IsManifold.of_le (I := 𝓡 2) (n := ∞) (by decide)
  have hn (t : ℝ) (ht : t ≤ 0) :
      SliceNoncollapsed (A.flow.S.metric t) d ∧ SliceNoncollapsed (B.flow.S.metric t) d := by
    have nc := (h.nc t ht).cross e
    rw [he _ ht] at nc
    exact surface_nc (A.flow.complete _ ht) (B.flow.complete _ ht)
      (ricci_lower (A.kahler t ht) (A.bk t ht)) (ricci_lower (B.kahler t ht) (B.bk t ht))
      nc hd (min_le_left _ _) (surface_pinched e (he t ht) (hp t ht)
        (fun x => (h.curvature ht x).1) hd')
  exact ⟨d,(hn 0 le_rfl).1.1,
    ⟨A.kahler,A.bk,uniform_of_type A.decay,fun t ht => (hn t ht).1⟩,
    ⟨B.kahler,B.bk,uniform_of_type B.decay,fun t ht => (hn t ht).2⟩⟩

theorem AncientFlow.KappaSolution.kappa_surfaces_four [CompactSpace M]
    (h : F.KappaSolution J κ) (hd : n = 4) {b : ℝ} (hb : b < 0) {p : M}
    (hp : ∃ e, ProductAt (F.S.metric b) J p e) :
    ∃ (s : ℝ) (_ : s ≤ b) (hs : s ≤ 0) (A B : CompactSurface.{u}) (d : ℝ),
      SurfaceFactors (F.endingAt hs) J A B ∧ 0 < d ∧
      A.flow.KappaSolution A.complex d ∧ B.flow.KappaSolution B.complex d := by
  obtain ⟨a,ha,hpin⟩ := uniform_pinching h
  obtain ⟨T,hT⟩ := eventually_atTop.1 hpin
  let s := min b (-T)
  have hsb : s ≤ b := min_le_left _ _
  have hs := hsb.trans_lt hb
  obtain ⟨A,B,hAB⟩ := h.surface_factors_four hd hs (h.product_past_four hd hb hp s hsb p)
  refine ⟨s,hsb,hs.le,A,B,?_⟩
  obtain ⟨d,hd',hA,hB⟩ := hAB.kappa (h.endingAt hs.le) ha (by
    intro t ht x v
    have hu := hT (-(s+t)) (by linarith only [ht,show s ≤ -T from min_le_right _ _]) x v
    rw [neg_neg] at hu
    exact hu)
  exact ⟨d,hAB,hd',hA,hB⟩

end AncientKRF
end

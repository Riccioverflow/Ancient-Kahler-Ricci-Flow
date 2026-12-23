import FullKRF.CountFiber
import FullKRF.RealFinite
import DifferentialGeometry.Topology.Covering.Fiber.Equivalence

/-! # The fundamental group order cannot drop in a pointed limit with bounded representatives -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology.Covering DifferentialGeometry.Topology.Covering.UniversalCover
namespace AncientKRF.Exhaustion
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X] [T2Space X]
    [ConnectedSpace X] [Inhabited X] [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    [ConnectedSpace Y] [Inhabited Y] [LocallyPathConnectedSpace Y] [SemilocallySimplyConnectedSpace Y]

include n in
theorem card_limit [T2Space Y] [Finite (FundamentalGroup X (default : X))]
    {u : ℕ → X → Y} (hu : OnCompacts u) (hb : ∀ i, u i default = default)
    {K : Set X} (hc : IsCompact K) (hx : default ∈ K)
    (hi : ∀ᶠ i in atTop, InjOn (u i) K)
    (hj : ∀ᶠ i in atTop, JoinedFiber (proj : UniversalCover Y → Y) default (u i '' K)) :
    Nat.card (FundamentalGroup Y (default : Y)) ≤ Nat.card (FundamentalGroup X (default : X)) := by
  let : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  let : PathConnectedSpace Y := PathConnectedSpace.of_locallyPathConnectedSpace
  let p := (proj : UniversalCover X → X)
  let q := (proj : UniversalCover Y → Y)
  have hp : IsCoveringMap p := proj_isCoveringMap
  have hq : IsCoveringMap q := proj_isCoveringMap
  have hs : Function.Surjective q :=
    DifferentialGeometry.Topology.universalCover_proj_surjective_of_pathConnected
  have hl : OnCompacts (fun i => u i ∘ p) := by
    intro A hA
    filter_upwards [hu _ (hA.image hp.continuous)] with i h using
      h.comp hp.continuous.continuousOn (mapsTo_image p A)
  have hc' : IsCompact (p ⁻¹' K) :=
    (Paper.proper_projection (n := n) (M := X)).isCompact_preimage hc
  have ht := lift_compact (E := EuclideanSpace ℝ (Fin n)) hq hs hl hc'
  obtain ⟨i,⟨⟨hi',hj'⟩,hu'⟩,g,hg,he⟩ := (((hi.and hj).and (hu _ hc)).and ht).exists
  let ex := fibreEquivFundamentalGroup hp default ⟨basePoint,rfl⟩
  let ey := fibreEquivFundamentalGroup hq default ⟨basePoint,rfl⟩
  let : Finite (p ⁻¹' {default}) := Finite.of_equiv _ ex.symm
  rw [← Nat.card_congr ey,← Nat.card_congr ex]
  have hv := card_fiber_le hp hq hc hu' hi' hg he hx (a := basePoint) rfl
    (show JoinedFiber q (u i default) (u i '' K) from by rw [hb]; exact hj')
  rw [hb] at hv
  exact hv

end AncientKRF.Exhaustion
end

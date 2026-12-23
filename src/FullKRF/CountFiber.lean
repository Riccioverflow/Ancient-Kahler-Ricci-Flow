import FullKRF.LiftCompact

/-! # Counting fibers by lifting loops from the image of a compact set -/
noncomputable section
open Function Set Filter
open scoped Topology unitInterval
namespace AncientKRF.Exhaustion
variable {X Y A B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace A] [TopologicalSpace B] {p : A → X} {q : B → Y}

/-- Paths in the covering space can be chosen inside the inverse image of the set. -/
def JoinedFiber (q : B → Y) (y : Y) (S : Set Y) : Prop :=
  ∀ b d : B, q b = y → q d = y → ∃ γ : Path b d, ∀ t, q (γ t) ∈ S

theorem onto_fiber (hp : IsCoveringMap p) (hq : IsCoveringMap q) {K : Set X}
    {u : X → Y} {v : Y → X} (hv : ContinuousOn v (u '' K)) (hi : LeftInvOn v u K)
    {g : A → B} (hg : ContinuousOn g (p ⁻¹' K)) (he : EqOn (q ∘ g) (u ∘ p) (p ⁻¹' K))
    {x : X} (hx : x ∈ K) {a : A} (ha : p a = x)
    (hj : JoinedFiber q (u x) (u '' K)) :
    (q ⁻¹' {u x}) ⊆ g '' (p ⁻¹' {x}) := by
  have hax : q (g a) = u x := (he (show a ∈ p ⁻¹' K from (show p a ∈ K by rwa [ha]))).trans (congrArg u ha)
  intro b hb
  obtain ⟨γ,hγ⟩ := hj (g a) b hax hb
  let δ : C(I,X) := ⟨v ∘ (q ∘ γ), hv.comp_continuous (hq.continuous.comp γ.continuous) hγ⟩
  have hδ : δ 0 = p a := by
    change v (q (γ 0)) = _
    rw [γ.source,hax,hi hx,ha]
  let D := hp.liftPath δ a hδ
  have hD (t : I) : p (D t) = v (q (γ t)) := congrFun (hp.liftPath_lifts δ a hδ) t
  have hDt (t : I) : D t ∈ p ⁻¹' K ∧ u (p (D t)) = q (γ t) := by
    obtain ⟨y,hy,hy'⟩ := hγ t
    rw [mem_preimage,hD,← hy',hi hy]
    exact ⟨hy,rfl⟩
  have hcomp : q ∘ (g ∘ D) = q ∘ γ := funext fun t => (he (hDt t).1).trans (hDt t).2
  have hγ' : g ∘ D = γ := hq.eq_of_comp_eq
    (hg.comp_continuous D.continuous (fun t => (hDt t).1)) γ.continuous hcomp
    (a := 0) (by change g (D 0) = γ 0; rw [γ.source]; exact congrArg g (hp.liftPath_zero ..))
  refine ⟨D 1,?_,(congrFun hγ' 1).trans γ.target⟩
  change p (D 1) = x
  rw [hD,γ.target,show q b = u x from hb,hi hx]

theorem card_fiber_le [T2Space Y] (hp : IsCoveringMap p) (hq : IsCoveringMap q) {K : Set X}
    (hc : IsCompact K) {u : X → Y} (hu : ContinuousOn u K) (hinj : InjOn u K)
    {g : A → B} (hg : ContinuousOn g (p ⁻¹' K)) (he : EqOn (q ∘ g) (u ∘ p) (p ⁻¹' K))
    {x : X} (hx : x ∈ K) {a : A} (ha : p a = x)
    (hj : JoinedFiber q (u x) (u '' K)) [Finite (p ⁻¹' {x})] :
    Nat.card (q ⁻¹' {u x}) ≤ Nat.card (p ⁻¹' {x}) := by
  classical
  let : Nonempty X := ⟨x⟩
  let v := invFunOn u K
  have hi : LeftInvOn v u K := hinj.leftInvOn_invFunOn
  have hv : ContinuousOn v (u '' K) := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hc
    have hem : Topology.IsEmbedding (K.domRestrict u) :=
      ((continuousOn_iff_continuous_domRestrict.mp hu).isClosedEmbedding
        (fun z z' h => Subtype.ext (hinj z.2 z'.2 h))).isEmbedding
    have hm : MapsTo v (u '' K) K := by
      rintro _ ⟨z,hz,rfl⟩
      rwa [hi hz]
    let φ : (u '' K) → K := fun y => ⟨v y,hm y.2⟩
    have hφ : Continuous φ := by
      apply hem.continuous_iff.mpr
      have hid : K.domRestrict u ∘ φ = Subtype.val := by
        funext z
        change u (v z) = z
        obtain ⟨y,hy,he⟩ := z.2
        rw [← he,hi hy]
      rw [hid]
      exact continuous_subtype_val
    exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hφ)
  have hs := onto_fiber hp hq hv hi hg he hx ha hj
  have hf : (p ⁻¹' {x}).Finite := Set.toFinite _
  exact (Set.ncard_le_ncard hs (hf.image g)).trans Set.ncard_image_le

end AncientKRF.Exhaustion
end

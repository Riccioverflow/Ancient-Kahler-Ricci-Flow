import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-! # Transport of nullhomotopies along an exhaustion in Theorem 2.15 -/
noncomputable section
open Set Filter ContinuousMap
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Soul
universe u v w
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
variable {X : Type u} [TopologicalSpace X] {M : Type v} [TopologicalSpace M]
    {N : Type w} [TopologicalSpace N]

/-- A homotopy whose whole image stays inside a prescribed set. -/
def Within (U : Set M) (f g : C(X,M)) : Prop :=
  ∃ H : f.Homotopy g, ∀ z, H z ∈ U

def Shrinks (X : Type u) [TopologicalSpace X] (S T U : Set M) : Prop :=
  ∀ f : C(X,M), (∀ x, f x ∈ S) → ∃ g : C(X,M), (∀ x, g x ∈ T) ∧ Within U f g

def Vanishes (X : Type u) [TopologicalSpace X] (S U : Set M) : Prop :=
  ∀ f : C(X,M), (∀ x, f x ∈ S) → ∃ p : M, Within U f (.const X p)

variable {U V S T : Set M} {f g h : C(X,M)}

theorem Within.mono (H : Within U f g) (hu : U ⊆ V) : Within V f g := by
  obtain ⟨H,hH⟩ := H
  exact ⟨H,fun z => hu (hH z)⟩

theorem Within.trans (H : Within U f g) (K : Within U g h) : Within U f h := by
  obtain ⟨H,hH⟩ := H
  obtain ⟨K,hK⟩ := K
  refine ⟨H.trans K,fun z => ?_⟩
  rw [Homotopy.trans_apply]
  split
  · exact hH _
  · exact hK _

theorem Within.map (H : Within U f g) {φ : M → N} (hc : ContinuousOn φ U)
    {W : Set N} (hφ : MapsTo φ U W)
    {p q : C(X,N)} (hp : ∀ x, φ (f x) = p x) (hq : ∀ x, φ (g x) = q x) :
    Within W p q := by
  obtain ⟨K,hK⟩ := H
  let L : p.Homotopy q :=
    { toFun := φ ∘ K
      continuous_toFun := hc.comp_continuous K.continuous hK
      map_zero_left := fun x => (congrArg φ (K.apply_zero x)).trans (hp x)
      map_one_left := fun x => (congrArg φ (K.apply_one x)).trans (hq x) }
  exact ⟨L,fun z => hφ (hK z)⟩

theorem Shrinks.mono (H : Shrinks X S T U)
    {S' T' : Set M} (hs : S' ⊆ S) (ht : T ⊆ T') (hu : U ⊆ V) : Shrinks X S' T' V := by
  intro f hf
  obtain ⟨g,hg,hfg⟩ := H f fun x => hs (hf x)
  exact ⟨g,fun x => ht (hg x),hfg.mono hu⟩

theorem Shrinks.step (H : Shrinks X S T U) (K : Vanishes X T V) (hu : U ⊆ V) :
    Vanishes X S V := by
  intro f hf
  obtain ⟨g,hg,hfg⟩ := H f hf
  obtain ⟨p,hp⟩ := K g hg
  exact ⟨p,(hfg.mono hu).trans hp⟩

theorem eventually_vanishes [ContractibleSpace M] (X : Type u) [TopologicalSpace X]
    (s b : ℕ → Set M) (hs : ∀ i, IsCompact (closure (s i)))
    (hb : Monotone b)
    (he : ∀ K : Set M, IsCompact K → ∀ᶠ j in atTop, K ⊆ b j)
    (hr : ∀ᶠ i in atTop, Shrinks X (s (i+1)) (s i) (b i)) :
    ∀ᶠ j in atTop, Vanishes X (s j) (b j) := by
  obtain ⟨I,hI⟩ := eventually_atTop.mp hr
  obtain ⟨p,⟨H⟩⟩ := id_nullhomotopic M
  have hK := (isCompact_univ.prod (hs I)).image H.continuous
  filter_upwards [eventually_ge_atTop I,he _ hK] with j hj hU
  have hbase : Vanishes X (s I) (b j) := by
    intro f hf
    let H' : f.Homotopy (.const X p) :=
      { toFun := fun z => H (z.1,f z.2)
        continuous_toFun := H.continuous.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))
        map_zero_left := fun x => H.apply_zero (f x)
        map_one_left := fun x => H.apply_one (f x) }
    exact ⟨p,H',fun z => hU ⟨(z.1,f z.2),⟨mem_univ _,subset_closure (hf z.2)⟩,rfl⟩⟩
  suffices ∀ i, I ≤ i → i ≤ j → Vanishes X (s i) (b j) from this j hj le_rfl
  intro i hi
  induction i,hi using Nat.le_induction with
  | base => exact fun _ => hbase
  | succ i hi ih =>
    intro hij
    exact (hI i hi).step (ih (by omega)) (hb (by omega))

end Soul

end Paper
end AncientKRF
end

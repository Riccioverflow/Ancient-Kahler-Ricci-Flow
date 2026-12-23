import FullKRF.FiniteOrbit

/-! # Connected open subsets of a finite Euclidean quotient -/
noncomputable section
open Set Function
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Atlas
set_option maxHeartbeats 600000

variable {Γ V : Type*} [Group Γ] [NormedAddCommGroup V]
variable (ρ : Γ →* (V ≃ᵢ V)) {R r : ℝ}

def preserves (C : Set V) : Subgroup Γ where
  carrier := {a | ∀ z, ρ a z ∈ C ↔ z ∈ C}
  one_mem' := by
    intro z
    rw [map_one]
    rfl
  mul_mem' := by
    intro a b ha hb z
    rw [map_mul,IsometryEquiv.mul_apply,ha,hb]
  inv_mem' := by
    intro a ha z
    have he := ha (ρ a⁻¹ z)
    rw [← IsometryEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one] at he
    exact he.symm

variable {ρ} {U : Set (Base ρ)} {x y : V}

theorem translate_component (a : Γ) {S : Set V} (hs : IsPreconnected S)
    (hsub : S ⊆ pr ρ ⁻¹' U) (hy : y ∈ S) (ha : ρ a y ∈ connectedComponentIn (pr ρ ⁻¹' U) x) :
    MapsTo (ρ a) S (connectedComponentIn (pr ρ ⁻¹' U) x) := by
  rw [connectedComponentIn_eq ha]
  apply mapsTo_iff_image_subset.mpr
  apply (hs.image _ (ρ a).continuous.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ hy)
  rintro _ ⟨z,hz,rfl⟩
  rw [mem_preimage,pr_act]
  exact hsub hz

theorem preserves_component (a : Γ)
    (hy : y ∈ connectedComponentIn (pr ρ ⁻¹' U) x)
    (ha : ρ a y ∈ connectedComponentIn (pr ρ ⁻¹' U) x) :
    a ∈ preserves ρ (connectedComponentIn (pr ρ ⁻¹' U) x) := by
  have hi (z : V) : ρ a⁻¹ (ρ a z) = z := by
    rw [← IsometryEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one]
    rfl
  intro z
  constructor
  · intro hz
    have h := translate_component a⁻¹ isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) ha (by rw [hi]; exact hy) hz
    rwa [hi] at h
  exact fun hz => translate_component a isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) hy ha hz

variable [Finite Γ] [LocallyConnectedSpace V]

theorem component_surj (hu : IsConnected U) (ho : IsOpen U) (hx : pr ρ x ∈ U) :
    pr ρ '' connectedComponentIn (pr ρ ⁻¹' U) x = U := by
  let W := pr ρ ⁻¹' U
  let C := connectedComponentIn W x
  let B := pr ρ '' C
  have hw : IsOpen W := ho.preimage (pr_lipschitz ρ).continuous
  have hB : IsOpen B := pr_open ρ _ hw.connectedComponentIn
  have hsub : B ⊆ U := image_subset_iff.mpr (connectedComponentIn_subset W x)
  have hdis : IsOpen (U \ B) := by
    rw [isOpen_iff_forall_mem_open]
    intro q hq
    obtain ⟨z,rfl⟩ := pr_surj ρ q
    have hz : z ∈ W := hq.1
    let D := connectedComponentIn W z
    refine ⟨pr ρ '' D,?_,pr_open ρ _ hw.connectedComponentIn,
      mem_image_of_mem _ (mem_connectedComponentIn hz)⟩
    rintro _ ⟨w,hw',rfl⟩
    refine ⟨connectedComponentIn_subset W z hw',?_⟩
    rintro ⟨v,hv,he⟩
    obtain ⟨a,ha⟩ := (pr_eq ρ).mp he
    have hm : ρ a w ∈ C := ha.symm ▸ hv
    have h := translate_component a isPreconnected_connectedComponentIn
      (connectedComponentIn_subset W z) hw' hm (mem_connectedComponentIn hz)
    exact hq.2 ⟨ρ a z,h,pr_act ρ a z⟩
  apply Set.Subset.antisymm hsub
  intro q hq
  by_contra hn
  have hcov : U ⊆ B ∪ (U \ B) := by intro z hz; by_cases h : z ∈ B <;> simp [h,hz]
  have hb : pr ρ x ∈ B := mem_image_of_mem _ (mem_connectedComponentIn hx)
  obtain ⟨w,_,hm,hne⟩ := hu.2 B _ hB hdis hcov ⟨_,hx,hb⟩ ⟨q,hq,hq,hn⟩
  exact hne.2 hm

theorem connected_open (hu : IsConnected U) (ho : IsOpen U) :
    ∃ C : Set V, IsOpen C ∧ IsConnected C ∧ pr ρ '' C = U ∧
      ∀ x ∈ C, ∀ y ∈ C, pr ρ x = pr ρ y ↔ ∃ a : preserves ρ C, ρ a.val y = x := by
  obtain ⟨q,hq⟩ := hu.1
  obtain ⟨p,rfl⟩ := pr_surj ρ q
  let C := connectedComponentIn (pr ρ ⁻¹' U) p
  refine ⟨C,(ho.preimage (pr_lipschitz ρ).continuous).connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr hq,component_surj hu ho hq,?_⟩
  intro x hx y hy
  rw [pr_eq]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨⟨a,preserves_component a hy hx⟩,rfl⟩
  rintro ⟨a,ha⟩
  exact ⟨a.val,ha⟩

end Atlas

end Paper
end AncientKRF
end

import Mathlib.Topology.Homotopy.Lifting

/-!
# Gluing unique local extensions by lifting the identity map

The total space carries the topology for which the local sections form
open sheets. In particular the covering fibers are discrete, even when
the original fibers are vector spaces.
-/
noncomputable section
open Set Filter Function
open scoped Topology
namespace AncientKRF.Flat

variable {M : Type*} [TopologicalSpace M] {T : Type*} {F : M → Type*}
  {π : T → M}

structure Sheets (π : T → M) (F : M → Type*) where
  U : M → Set M
  op : ∀ p, IsOpen (U p)
  self : ∀ p, p ∈ U p
  sec : ∀ p, F p → M → T
  proj : ∀ p v x, x ∈ U p → π (sec p v x) = x
  unique : ∀ p x, x ∈ U p → Injective (fun v => sec p v x)
  covers : ∀ p z, π z ∈ U p → ∃ v, sec p v (π z) = z
  agree : ∀ p v q w x, x ∈ U p → x ∈ U q → sec p v x = sec q w x →
    sec p v =ᶠ[𝓝 x] sec q w

namespace Sheets
variable (A : Sheets π F)

@[instance_reducible] def top : TopologicalSpace T :=
  ⨆ p, ⨆ v, TopologicalSpace.coinduced (fun y : A.U p => A.sec p v y) inferInstance

theorem open_iff {s : Set T} :
    @IsOpen _ A.top s ↔ ∀ p v, IsOpen ((fun y : A.U p => A.sec p v y) ⁻¹' s) := by
  simp_rw +instances [top, isOpen_iSup_iff, isOpen_coinduced]

theorem sec_cont (p : M) (v : F p) :
    @Continuous _ _ _ A.top (fun y : A.U p => A.sec p v y) :=
  continuous_def.mpr fun _ h => (A.open_iff.mp h) p v

theorem proj_cont : @Continuous _ _ A.top _ π := by
  refine continuous_def.mpr fun s h => A.open_iff.mpr fun p v => ?_
  have e : (fun y : A.U p => A.sec p v y) ⁻¹' (π ⁻¹' s) =
      (Subtype.val : A.U p → M) ⁻¹' s := by
    ext x
    simp only [mem_preimage, A.proj p v x x.2]
  rw [e]
  exact h.preimage continuous_subtype_val

def sheet (p : M) (v : F p) : Set T := A.sec p v '' A.U p

theorem sheet_value {p : M} {v : F p} {z : T} (hz : z ∈ A.sheet p v) :
    π z ∈ A.U p ∧ A.sec p v (π z) = z := by
  obtain ⟨x,hx,rfl⟩ := hz
  rw [A.proj p v x hx]
  exact ⟨hx,rfl⟩

theorem sheet_open (p : M) (v : F p) : @IsOpen _ A.top (A.sheet p v) := by
  refine A.open_iff.mpr fun q w => isOpen_iff_mem_nhds.mpr fun y hy => ?_
  have a : A.sec q w y ∈ A.sheet p v := hy
  have b := A.sheet_value a
  rw [A.proj q w y y.2] at b
  have eq := A.agree p v q w y b.1 y.2 b.2
  have c : ContinuousAt (Subtype.val : A.U q → M) y := continuousAt_subtype_val
  filter_upwards [c.eventually eq, c.eventually ((A.op p).eventually_mem b.1)] with x ex hx
  exact ⟨x.val,hx,ex⟩

end Sheets
end AncientKRF.Flat

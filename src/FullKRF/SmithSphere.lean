import FullKRF.SmithFixed
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Convex.Contractible

/-! # Involutions with an isolated fixed point on a topological sphere -/
noncomputable section
namespace AncientKRF.Paper.Smith
open Set Function
variable {X : Type*}
set_option maxHeartbeats 750000

open Filter Topology
variable [TopologicalSpace X] [T2Space X] {n : ℕ} {T : X → X}
abbrev StdSphere (n : ℕ) := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)
local notation "E" => EuclideanSpace ℝ (Fin n)

def puncture (e : X ≃ₜ StdSphere n) (p : X) : {x : X // x ≠ p} ≃ₜ E := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let A := stereographic' n (e p)
  have h (x : X) : x ≠ p ↔ e x ∈ A.source := by
    simp [A]
  exact (e.subtype h).trans (A.toHomeomorphSourceTarget.trans
    ((Homeomorph.setCongr (stereographic'_target (e p))).trans (Homeomorph.Set.univ _)))

def away (T : X → X) (hi : Involutive T) {p : X} (hp : T p = p) :
    {x : X // x ≠ p} → {x : X // x ≠ p} :=
  fun x => ⟨T x,fun he => x.property (hi.injective (he.trans hp.symm))⟩

omit [T2Space X] in
theorem away_cont (ht : Continuous T) (hi : Involutive T) {p : X} (hp : T p = p) :
    Continuous (away T hi hp) :=
  (ht.comp continuous_subtype_val).subtype_mk _

omit [TopologicalSpace X] [T2Space X] in
theorem away_sq (hi : Involutive T) {p : X} (hp : T p = p) :
    Involutive (away T hi hp) :=
  fun _ => Subtype.ext (hi _)

theorem second (e : X ≃ₜ StdSphere n) (ht : Continuous T) (hi : Involutive T)
    {p : X} (hp : T p = p) : ∃ q : X, q ≠ p ∧ T q = q := by
  let Y := {x : X // x ≠ p}
  let d := puncture e p
  let : ContractibleSpace Y := d.contractibleSpace
  have hc (i : Fin n) : Continuous (fun y => d y i) :=
    (PiLp.continuous_apply _ _ i).comp d.continuous
  obtain ⟨q,hq⟩ := exists_fixed (away_cont ht hi hp) (away_sq hi hp) hc
    (fun x y h => d.injective (by ext i; exact h i))
  exact ⟨q,q.property,congrArg Subtype.val hq⟩

theorem unique_other [RegularSpace X] (e : X ≃ₜ StdSphere n) (ht : Continuous T) (hi : Involutive T)
    {p q : X} (hp : T p = p) (hq : T q = q) (hne : q ≠ p)
    (his : ∀ᶠ y in 𝓝 p, T y = y → y = p) {r : X} (hr : T r = r) (hrp : r ≠ p) :
    r = q := by
  by_contra hn
  let Y := {x : X // x ≠ q}
  let d := puncture e q
  let : ContractibleSpace Y := d.contractibleSpace
  have hc (i : Fin n) : Continuous (fun y => d y i) :=
    (PiLp.continuous_apply _ _ i).comp d.continuous
  let a : Y := ⟨p,hne.symm⟩
  let b : Y := ⟨r,hn⟩
  have ha : away T hi hq a = a := Subtype.ext hp
  have hb : away T hi hq b = b := Subtype.ext hr
  apply hrp
  suffices he : b = a from congrArg (Subtype.val : Y → X) he
  apply isolated_unique (away_cont ht hi hq) (away_sq hi hq) hc
    (fun x y h => d.injective (by ext i; exact h i)) ha hb
  have hx : Tendsto (Subtype.val : Y → X) (𝓝 a) (𝓝 p) := continuous_subtype_val.tendsto a
  filter_upwards [hx.eventually his] with y hy
  exact fun h => Subtype.ext (hy (congrArg Subtype.val h))

end AncientKRF.Paper.Smith
end

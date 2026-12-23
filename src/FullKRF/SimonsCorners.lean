import FullKRF.SimonsMinimal

/-! # The diagonal and mixed blocks of the skew algebra -/
noncomputable section
namespace AncientKRF.Paper.Simons
open Rigidity CurvatureTrace
open scoped RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "EndV" => Module.End ℝ V
local notation "𝓡" => Rigidity.Operator V
variable {H : Submodule ℝ (Module.End ℝ V)}
    {R T : Rigidity.Operator V} {A B : Module.End ℝ V} {x y z w : V}
    {U : Submodule ℝ (Rigidity.Operator V)} {E : Submodule ℝ V}

variable {P : Module.End ℝ V}

structure Inside (H : Submodule ℝ EndV) (P A : EndV) : Prop where
  mem : A ∈ H
  out : ∀ v, P (A v) = A v
  src : ∀ v, A (P v) = A v

structure Across (H : Submodule ℝ EndV) (P A : EndV) : Prop where
  mem : A ∈ H
  flip : ∀ v, P (A v) + A (P v) = A v

theorem Inside.kill (ha : Inside H P A) (hx : P x = 0) : A x = 0 := by
  rw [← ha.src x,hx,map_zero]

theorem Inside.bracket (ha : Inside H P A) (hb : Inside H P B) (hs : System H) :
    Inside H P (A * B - B * A) := by
  refine ⟨hs.closed ha.mem hb.mem,?_,?_⟩ <;>
    intro v <;> simp [ha.out,ha.src,hb.out,hb.src]

theorem Across.zero (ha : Across H P A) (hx : P x = x) : P (A x) = 0 := by
  have hh := ha.flip x
  rwa [hx,add_eq_right] at hh

theorem Across.fixed (ha : Across H P A) (hx : P x = 0) : P (A x) = A x := by
  have hh := ha.flip x
  rwa [hx,map_zero,add_zero] at hh

theorem Across.bracket (ha : Across H P A) (hb : Inside H P B) (hs : System H) :
    Across H P (A * B - B * A) := by
  refine ⟨hs.closed ha.mem hb.mem,fun v => ?_⟩
  have h : B (A (P v)) = 0 := by
    have hh := congrArg B (ha.flip v)
    rwa [map_add,hb.src,add_eq_left] at hh
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,map_sub,ha.zero (hb.out _),hb.out,hb.src,h]
  abel

theorem MinimalProjection.inside (hp : MinimalProjection H P) (ha : A ∈ H) :
    Inside H P (P * A * P) := by
  constructor
  · have hh := H.sub_mem (hp.good.anti (hp.good.anti ha)) (hp.good.anti ha)
    apply (Submodule.smul_mem_iff H (by norm_num : (2:ℝ) ≠ 0)).mp
    rw [two_smul]
    convert hh using 1
    rw [mul_add,add_mul,← mul_assoc P P A,mul_assoc A P P,hp.idem]
    noncomm_ring
  · intro v
    simp only [mul_apply_eq_comp,hp.proj]
  intro v
  simp only [mul_apply_eq_comp,hp.proj]

theorem MinimalProjection.across (hp : MinimalProjection H P) (ha : A ∈ H) :
    Across H P (P * A + A * P - P * A * P - P * A * P) := by
  have hh := (hp.inside ha).mem
  refine ⟨H.sub_mem (H.sub_mem (hp.good.anti ha) hh) hh,fun v => ?_⟩
  simp only [LinearMap.sub_apply,LinearMap.add_apply,mul_apply_eq_comp,map_sub,map_add,hp.proj]
  abel

end AncientKRF.Paper.Simons
end

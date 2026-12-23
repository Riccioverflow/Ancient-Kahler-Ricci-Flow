import FullKRF.SimonsLeast

/-! # A minimal projection compresses every admissible symmetric map to a scalar -/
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

structure MinimalProjection (H : Submodule ℝ EndV) (P : EndV) : Prop extends Least H P where
  idem : P * P = P

theorem MinimalProjection.proj (h : MinimalProjection H P) (x : V) : P (P x) = P x :=
  LinearMap.congr_fun h.idem x

theorem MinimalProjection.fixes (h : MinimalProjection H P) (hx : x ∈ LinearMap.range P) :
    P x = x := by
  obtain ⟨v,rfl⟩ := hx
  exact h.proj _

variable [FiniteDimensional ℝ V]

theorem Least.project (h : Least H A) (hs : System H) : ∃ P, MinimalProjection H P := by
  obtain ⟨x,r,he,hx,hr,hm⟩ := h.good.eigen h.nonzero
  have hh : A * A - r • A = 0 := by
    apply h.zero ((h.good.square hs).sub (h.good.smul r)) _ hx hm
    · rw [LinearMap.sub_apply,mul_apply_eq_comp,LinearMap.smul_apply,he,map_smul,he,sub_self]
    rintro _ ⟨v,rfl⟩
    exact ⟨A v - r • v,by rw [map_sub,map_smul]; rfl⟩
  have hz : r⁻¹ • A ≠ 0 := smul_ne_zero (inv_ne_zero hr) h.nonzero
  have hl : LinearMap.range (r⁻¹ • A) ≤ LinearMap.range A := by
    rintro _ ⟨v,rfl⟩
    exact ⟨r⁻¹ • v,map_smul A _ _⟩
  refine ⟨r⁻¹ • A,⟨h.good.smul _,hz,fun B hb he => h.small B hb (he.trans_le hl)⟩,?_⟩
  rw [smul_mul_assoc,mul_smul_comm,sub_eq_zero.mp hh,inv_smul_smul₀ hr]

theorem MinimalProjection.scalar (h : MinimalProjection H P) (ha : Jordan H A)
    (he : LinearMap.range A ≤ LinearMap.range P) : ∃ r : ℝ, A = r • P := by
  by_cases hn : A = 0
  · exact ⟨0,by rw [zero_smul,hn]⟩
  obtain ⟨x,r,hex,hx,_,hm⟩ := ha.eigen hn
  refine ⟨r,sub_eq_zero.mp ?_⟩
  apply h.zero (ha.sub (h.good.smul r)) _ hx (he hm)
  · rw [LinearMap.sub_apply,LinearMap.smul_apply,hex,h.fixes (he hm),sub_self]
  rintro _ ⟨v,rfl⟩
  exact (LinearMap.range P).sub_mem (he ⟨v,rfl⟩) ((LinearMap.range P).smul_mem r ⟨v,rfl⟩)

theorem MinimalProjection.compression (h : MinimalProjection H P)
    (hs : System H) (ha : Jordan H A) : ∃ r : ℝ, P * A * P = r • P := by
  apply h.scalar (h.good.compress ha hs)
  rintro _ ⟨v,rfl⟩
  exact ⟨A (P v),rfl⟩

theorem System.proper_projection (hs : System H) (ha : Jordan H A)
    (hn : ¬ ∃ r : ℝ, A = r • (1 : EndV)) : ∃ P, MinimalProjection H P ∧ P ≠ 1 := by
  have hz : A ≠ 0 := fun e => hn ⟨0,by rw [zero_smul,e]⟩
  obtain ⟨B,hB⟩ := least_of_nonzero ha hz
  obtain ⟨P,hP⟩ := hB.project hs
  refine ⟨P,hP,fun hp => hn ?_⟩
  subst P
  obtain ⟨r,he⟩ := hP.compression hs ha
  exact ⟨r,by rwa [one_mul,mul_one] at he⟩

end AncientKRF.Paper.Simons
end

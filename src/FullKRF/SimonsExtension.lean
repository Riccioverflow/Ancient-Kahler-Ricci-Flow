import FullKRF.SimonsRelated

/-! # A compatible linear endomorphism on the entire representation from two orthogonal vectors -/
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

variable {P J : Module.End ℝ V}

structure Extension (H : Submodule ℝ EndV) (x y : V) (J : EndV) : Prop where
  left : J x = y
  square : ∀ v, J (J v) = -v
  skew : ∀ v w, ⟪J v,w⟫ = -⟪v,J w⟫
  action : ∀ ⦃A⦄, A ∈ H → J (A x) = A y

theorem Pair.extend [FiniteDimensional ℝ V] (h : Pair P x y) (hs : Transitive H)
    (hp : MinimalProjection H P) : ∃ J, Extension H x y J := by
  choose f hf using h.total hs
  have hu {v w : V} (hv : Related H x y v w) : f v = w :=
    h.unique hs.toSystem hp (hf _) hv
  let J : EndV :=
    { toFun := f
      map_add' := fun v w => hu ((hf v).add (hf w))
      map_smul' := fun r v => hu ((hf v).smul r) }
  have ht (v : V) : ⟪v,v⟫ = ⟪J v,J v⟫ ∧ ⟪v,J v⟫ = 0 :=
    h.preserve hs.toSystem hp (hf v)
  have hk (v w : V) : ⟪J v,w⟫ = -⟪v,J w⟫ := by
    have hh := (ht (v+w)).2
    rw [map_add,inner_add_left,inner_add_right,inner_add_right,(ht v).2,(ht w).2,
      real_inner_comm (J v) w] at hh
    linarith
  refine ⟨J,⟨hu ⟨1,0,H.zero_mem,by simp,by simp⟩,?_,hk,?_⟩⟩
  · intro v
    apply ext_inner_right ℝ
    intro w
    have hh := (ht (v+w)).1
    simp only [map_add,inner_add_left,inner_add_right,real_inner_comm v w,
      real_inner_comm (J v) (J w)] at hh
    rw [hk,inner_neg_left]
    linarith only [hh,(ht v).1,(ht w).1]
  intro A ha
  exact hu ⟨0,A,ha,by simp,by simp⟩

namespace Extension
theorem right (h : Extension H x y J) : J y = -x := by rw [← h.left,h.square]
theorem other (h : Extension H x y J) (ha : A ∈ H) : J (A y) = -A x := by
  rw [← h.action ha,h.square]

theorem commute_plane (h : Extension H x y J) (hp : Pair P x y)
    (ha : A ∈ H) (v : V) : J (A (P v)) = A (J (P v)) := by
  simp only [hp.expand,map_add,map_smul,h.action ha,h.other ha,h.left,h.right,map_neg]
end Extension

end AncientKRF.Paper.Simons
end

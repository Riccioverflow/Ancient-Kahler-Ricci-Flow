import FullKRF.SkewTrace

/-! # The negative trace pairing on a subspace of skew endomorphisms -/
noncomputable section
namespace AncientKRF
namespace Paper
namespace CurvatureTrace

open LinearMap
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    (B : LinearMap.BilinForm ℝ V) {A : Module.End ℝ V}


variable [DecidableEq ι] (H : Submodule ℝ (Module.End ℝ V))

def pairing : LinearMap.BilinForm ℝ H :=
  - (((LinearMap.llcomp ℝ V V V).compr₂ (trace ℝ V)).compl₁₂ H.subtype H.subtype)

theorem pairing_apply (C D : H) : pairing H C D = -trace ℝ V (C.val * D.val) := rfl

theorem pairing_symm : (pairing H).IsSymm := by
  constructor
  intro C D
  rw [pairing_apply,pairing_apply,trace_mul_comm]
  rfl

theorem pairing_pos (e : Module.Basis ι ℝ V)
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hp : ∀ v, v ≠ 0 → 0 < B v v)
    (hs : ∀ C : H, Skew B C.val) (C : H) (hc : C ≠ 0) :
    0 < pairing H C C := by
  rw [pairing_apply,trace_sq B e he (hs C)]
  have hn : ∃ i, C.val (e i) ≠ 0 := by
    by_contra! h
    apply hc
    apply Subtype.ext
    exact e.ext (fun i => h i)
  obtain ⟨i,hi⟩ := hn
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i,Finset.mem_univ _,hp _ hi⟩
  by_cases hj : C.val (e j) = 0
  · simp [hj]
  exact (hp _ hj).le

theorem pairing_skew (L : Module.End ℝ H)
    (hL : ∀ C, (L C).val = A * C.val - C.val * A) : Skew (pairing H) L := by
  intro C D
  simp only [pairing_apply,hL,sub_mul,mul_sub,map_sub,mul_assoc]
  rw [trace_mul_comm ℝ A (C.val * D.val),mul_assoc]
  ring

theorem adjoint_nonpos [FiniteDimensional ℝ V] (e : Module.Basis ι ℝ V)
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hp : ∀ v, v ≠ 0 → 0 < B v v)
    (hs : ∀ C : H, Skew B C.val) (L : Module.End ℝ H)
    (hL : ∀ C, (L C).val = A * C.val - C.val * A) :
    trace ℝ H (L * L) ≤ 0 :=
  skew_trace _ (pairing_symm H) (pairing_pos B H e he hp hs) (pairing_skew H L hL)

end CurvatureTrace

end Paper
end AncientKRF
end

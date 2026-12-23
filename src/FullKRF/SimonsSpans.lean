import FullKRF.SimonsSystem

/-! # A symmetric endomorphism commuting with irreducible curvature is scalar -/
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


def Spans (R : 𝓡) :=
  ∀ E : Submodule ℝ V, (∀ a b : V, ∀ ⦃x⦄, x ∈ E → R a b x ∈ E) →
    ∀ ⦃x⦄, x ∈ E → x ≠ 0 → ∀ y, y ∈ E

theorem Spans.irreducible (h : Spans R) (hr : Curvature H R) : Irreducible H :=
  fun E he => h E fun a b => he (hr.mem a b)

variable [FiniteDimensional ℝ V]

theorem Spans.scalar (h : Spans R) (ha : A.IsSymmetric)
    (hc : ∀ a b v : V, R a b (A v) = A (R a b v)) :
    ∃ c : ℝ, ∀ v : V, A v = c • v := by
  by_cases hz : Module.finrank ℝ V = 0
  · let : Subsingleton V := Module.finrank_zero_iff.mp hz
    exact ⟨0,fun _ => Subsingleton.elim _ _⟩
  let i : Fin (Module.finrank ℝ V) := ⟨0,Nat.pos_of_ne_zero hz⟩
  let c : ℝ := ha.eigenvalues rfl i
  obtain ⟨he,hn⟩ := ha.hasEigenvector_eigenvectorBasis rfl i
  have hs (a b : V) {v : V} (hv : v ∈ Module.End.eigenspace A c) :
      R a b v ∈ Module.End.eigenspace A c := by
    rw [Module.End.mem_eigenspace_iff,← hc,Module.End.mem_eigenspace_iff.mp hv,map_smul]
  exact ⟨c,fun v => Module.End.mem_eigenspace_iff.mp (h _ hs he hn v)⟩


end AncientKRF.Paper.Simons
end

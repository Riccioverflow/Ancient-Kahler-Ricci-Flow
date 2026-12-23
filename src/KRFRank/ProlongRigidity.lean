import KRFRank.MovingSpan

/-! # In the irreducible case a nonzero cubic rules out complex orthogonal pairs -/
noncomputable section
open scoped ContDiff Topology
open Set Filter
namespace AncientKRF.Holonomy

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false

local notation "EndV" => V →L[ℝ] V
local notation "df" => fderiv ℝ
variable {L : Submodule ℝ (V →L[ℝ] V)} {d r : ℕ} {P Q : V → V}

local notation "Form" => V →L[ℝ] V →L[ℝ] ℝ
variable {G : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] V} {x u y : V}

open NormedSpace
variable {A B : V →L[ℝ] V}

omit [FiniteDimensional ℝ V] in
theorem movingSpan_le (m : Hermitian G J) (W : Submodule ℝ V)
    (h : ∀ B ∈ L, B u ∈ W) (hj : ∀ B ∈ L, J (B u) ∈ W) :
    movingSpan L J u ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨B,hb,hr,hu,v,rfl⟩
  exact hr.mem m.square hu (h B hb) (hj B hb) v

theorem Active.transitive (ha : Active L 2) (hi : Irreducible L) (hl : CommutatorClosed L)
    (hj : ComplexLinear L J) (m : Hermitian G J) (ht : QuadraticTest L)
    (hu : u ≠ 0) (W : Submodule ℝ V) (h : ∀ B ∈ L, B u ∈ W)
    (h' : ∀ B ∈ L, J (B u) ∈ W) : W = ⊤ := by
  obtain ⟨p,q,hp,hq,hr⟩ := ha.rank_one m hj hl ht
  exact top_unique ((hi.moving_span hl hj m hp hq hr hu).symm.le.trans (movingSpan_le m W h h'))

theorem cubic_vanishes (hi : Irreducible L) (hl : CommutatorClosed L)
    (hj : ComplexLinear L J) (m : Hermitian G J) (ht : QuadraticTest L)
    (hu : u ≠ 0) (hy : y ≠ 0) (h : ∀ B ∈ L, G y (B u) = 0)
    (h' : ∀ B ∈ L, G y (J (B u)) = 0) (hp : Prolong L 2 P) (z : V) : P z = 0 := by
  by_contra hn
  have ha : Active L 2 := ⟨P,hp,z,hn⟩
  have he := ha.transitive hi hl hj m ht hu (LinearMap.ker (G y).toLinearMap) h h'
  have hh : y ∈ LinearMap.ker (G y).toLinearMap := by rw [he]; exact Submodule.mem_top
  exact (m.pos y hy).ne' (LinearMap.mem_ker.mp hh)

end AncientKRF.Holonomy
end

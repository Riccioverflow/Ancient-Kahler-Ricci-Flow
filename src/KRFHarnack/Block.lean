import KRFHarnack.Trace

/-! # Contraction of the Hessian at a null pair. -/
noncomputable section
namespace AncientKRF.Harnack

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {ι : Type*} [Fintype ι]

abbrev Form (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] V →ₗ[ℝ] ℝ

def block (A B C : Form V) : Form (V × V) :=
  let l := LinearMap.fst ℝ V V
  let r := LinearMap.snd ℝ V V
  A.compl₁₂ l l + B.compl₁₂ r r + C.compl₁₂ l r + C.flip.compl₁₂ r l

theorem block_apply (A B C : Form V) (x y : V × V) :
    block A B C x y = A x.1 y.1 + B x.2 y.2 + C x.1 y.2 + C y.1 x.2 := rfl

theorem block_trace (A B C : Form V)
    (sa : ∀ u v, A u v = A v u) (sb : ∀ u v, B u v = B v u)
    (h : ∀ u v, 0 ≤ A u u + B v v + 2 * C u v)
    (e : ι → V) :
    0 ≤ ∑ i, ∑ j, (A (e i) (e j) * B (e i) (e j) -
      C (e i) (e j) * C (e j) (e i)) := by
  have s (x y : V × V) : block A B C x y = block A B C y x := by
    rw [block_apply,block_apply,sa x.1 y.1,sb x.2 y.2]
    ring
  have p (x : V × V) : 0 ≤ block A B C x x := by
    rw [block_apply]
    linarith [h x.1 x.2]
  simpa [block_apply] using cross_trace (block A B C) s p
    (fun i => (e i,0)) (fun i => (0,e i))

end AncientKRF.Harnack

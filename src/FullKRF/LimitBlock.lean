import FullKRF.ComponentEquiv

/-! # Algebraic factors in a limiting product, allowing flattening as the scale goes to zero -/
noncomputable section
namespace AncientKRF
namespace Paper
open LinearMap CurvatureTrace
namespace Rigidity

set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    {B : LinearMap.BilinForm ℝ V} {A D : Module.End ℝ V}
    {R T : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V}


structure Block (V : Type*) [AddCommGroup V] [Module ℝ V] where
  B : LinearMap.BilinForm ℝ V
  pos : ∀ v, v ≠ 0 → 0 < B v v
  R : Operator V
  c : ℝ
  data : SymmetricData B R c
  simple : c ≠ 0 → Simple R
  flat : R = 0 ↔ c = 0

namespace Block
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

def scalar (P : Block V) := P.c * (Module.finrank ℝ V : ℝ)

theorem nonzero (P : Block V) (h : P.scalar ≠ 0) : P.c ≠ 0 := by
  intro he
  exact h (by rw [scalar,he,zero_mul])

structure Projection (P : Block V) (Q : Block W) where
  f : V →ₗ[ℝ] W
  g : W →ₗ[ℝ] V
  identity : Component P.R Q.R f g
  adjoint : ∀ x y, Q.B (f x) y = P.B x (g y)

namespace Projection

variable {P : Block V} {Q : Block W} (d : Projection P Q)

theorem target (h : P.scalar ≠ 0) (hf : d.f ≠ 0) : Q.c ≠ 0 :=
  fun hz => d.identity.nonflat (P.simple (P.nonzero h)) hf
    (fun hr => P.nonzero h (P.flat.mp hr)) (Q.flat.mpr hz)

def equiv (h : P.scalar ≠ 0) (hf : d.f ≠ 0) : V ≃ₗ[ℝ] W :=
  LinearEquiv.ofBijective d.f ⟨d.identity.injective (P.simple (P.nonzero h)) hf,
    d.identity.surjective (Q.simple (d.target h hf)) hf⟩

theorem metric (h : P.scalar ≠ 0) (hf : d.f ≠ 0) (x y : V) :
    Q.B (d.f x) (d.f y) = P.B x y :=
  d.identity.metric (P.simple (P.nonzero h)) (Q.simple (d.target h hf)) hf Q.data
    (d.target h hf) Q.pos d.adjoint x y

theorem scalar_eq [Nontrivial V] (h : P.scalar ≠ 0) (hf : d.f ≠ 0) : P.scalar = Q.scalar := by
  have he := d.identity.constant (P.simple (P.nonzero h)) (Q.simple (d.target h hf)) hf
    Q.data P.data P.pos (d.metric h hf)
  rw [scalar,scalar,he,(d.equiv h hf).finrank_eq]

end Projection
end Block

end Rigidity

end Paper
end AncientKRF
end

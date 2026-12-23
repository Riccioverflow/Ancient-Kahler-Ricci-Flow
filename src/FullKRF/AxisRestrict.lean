import FullKRF.AxisNormal

/-! # An infinitesimal symmetry is determined by four evaluations in dimension five -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
namespace AncientKRF.Paper.Isotropic
namespace ComplexStructure
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → V → V → V → ℝ} {P Q : Module.End ℝ V} {a b : V} {r : ℝ}

variable {u v : V × V} {D : LinearMap.BilinForm ℝ V}

/-- A skew form annihilating the complex bivector is determined on the
underlying real four-plane by four entries. -/
theorem zero_on_plane (ha : ∀ x y, D x y = -D y x)
    (hr : D u.1 v.1 = D u.2 v.2) (hi : D u.1 v.2 = -D u.2 v.1)
    (h₁ : D u.1 u.2 = 0) (h₂ : D u.1 v.1 = 0)
    (h₃ : D u.1 v.2 = 0) (h₄ : D v.1 v.2 = 0) (z w : Four) :
    D (realPart u v z) (realPart u v w) = 0 := by
  have hd (x : V) : D x x = 0 := by linarith [ha x x]
  have h₅ : D u.2 v.2 = 0 := hr.symm.trans h₂
  have h₆ : D u.2 v.1 = 0 := neg_eq_zero.mp (hi.symm.trans h₃)
  simp only [realPart_eval,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    ha u.2 u.1,ha v.1 u.1,ha v.1 u.2,ha v.2 u.1,ha v.2 u.2,ha v.2 v.1,
    hd,h₁,h₂,h₃,h₄,h₅,h₆,neg_zero,smul_zero,add_zero]

def entries (D : LinearMap.BilinForm ℝ V) (u v : V × V) :
    Module.End ℝ V →ₗ[ℝ] Four where
  toFun L := ![D u.1 (L u.2),D u.1 (L v.1),D u.1 (L v.2),D v.1 (L v.2)]
  map_add' a b := by funext i; fin_cases i <;> simp
  map_smul' c a := by funext i; fin_cases i <;> simp

theorem entries_inj [FiniteDimensional ℝ V] (h : Positive T)
    (hi : Function.Injective (realPart u v))
    (hp : ∀ x : V, x ≠ 0 → 0 < D x x) (hs : ∀ a b, D a b = D b a)
    (hd : Module.finrank ℝ V = 5)
    (hk : ∀ a b, D (P a) b = -D a (P b))
    (ht : TangentRow T u v P)
    (hr : D u.1 (P v.1) = D u.2 (P v.2)) (hc : D u.1 (P v.2) = -D u.2 (P v.1))
    (hz : entries D u v P = 0) : P = 0 := by
  let B : LinearMap.BilinForm ℝ V := D.compl₂ P
  apply ht.vanish h hi hp hs hk hd
  apply zero_on_plane (D := B) _ hr hc (congrFun hz 0) (congrFun hz 1)
    (congrFun hz 2) (congrFun hz 3)
  intro x y
  exact (hs _ _).trans (hk y x)

end ComplexStructure
end AncientKRF.Paper.Isotropic
end

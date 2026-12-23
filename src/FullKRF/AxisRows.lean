import FullKRF.AxisReal

/-! # Real equations for a complex plane annihilated by curvature -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
namespace AncientKRF.Paper.Isotropic
namespace ComplexStructure
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → V → V → V → ℝ} {P Q : Module.End ℝ V} {a b : V} {r : ℝ}

variable {u v w : V × V}

def Paired (T : V → V → V → V → ℝ) (u v : V × V) : Prop :=
  ∀ p q, T u.1 v.1 p q = T u.2 v.2 p q ∧ T u.1 v.2 p q = -T u.2 v.1 p q

def rot (u : V × V) : V × V := (-u.2,u.1)

theorem paired_iff (h : IsAlgCurvForm T) : Paired T u v ↔
    ∀ p q, extendCurvature T (starVec u) (starVec v) p q = 0 := by
  constructor
  · intro hu p q
    have he (x y : V) : extendPair T (starVec u) (starVec v) x y = 0 := by
      simp [extendPair,starVec,neg₁ h,neg₂ h,(hu x y).1,(hu x y).2]
    simp [extendCurvature,he]
  intro hu p q
  have he := hu (p,0) (q,0)
  rw [first_pair h] at he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp [extendPair,starVec,neg₁ h,neg₂ h] at hr hi
  constructor <;> linarith

theorem paired_self (h : IsAlgCurvForm T) (u : V × V) : Paired T u u := by
  intro p q
  exact ⟨by linarith [h.anti_first u.1 u.1 p q,h.anti_first u.2 u.2 p q],h.anti_first ..⟩

theorem Paired.swap (hu : Paired T u v) (h : IsAlgCurvForm T) : Paired T v u := by
  intro p q
  obtain ⟨hr,hi⟩ := hu p q
  rw [h.anti_first v.1 u.1,h.anti_first v.2 u.2,h.anti_first v.1 u.2,
    h.anti_first v.2 u.1,hr,hi]
  simp

theorem Paired.rotate (hu : Paired T u v) (h : IsAlgCurvForm T) : Paired T (rot u) v := by
  intro p q
  simp only [rot,neg₁ h,(hu p q).1,(hu p q).2,and_self]

theorem Paired.add (hu : Paired T u w) (hv : Paired T v w) (h : IsAlgCurvForm T) :
    Paired T (u + v) w := by
  intro p q
  simp only [Prod.fst_add,Prod.snd_add,h.add_left,(hu p q).1,(hu p q).2,
    (hv p q).1,(hv p q).2,neg_add,and_self]

theorem Paired.smul (hu : Paired T u v) (h : IsAlgCurvForm T) (s : ℝ) :
    Paired T (s • u) v := by
  intro p q
  simp only [Prod.smul_fst,Prod.smul_snd,h.smul_left,(hu p q).1,(hu p q).2,mul_neg,and_self]

theorem Paired.vertical (hu : Paired T u (0,b)) (h : Positive T) (hb : b ≠ 0) :
    (∃ s : ℝ, s • b = u.1) ∧ (∃ s : ℝ, s • b = u.2) := by
  have hi := (hu u.1 b).2
  have hr := (hu u.2 b).1
  simp only [zero₂ h.alg,neg_zero] at hi hr
  exact ⟨h.multiple hb hi,h.multiple hb hr.symm⟩

end ComplexStructure
end AncientKRF.Paper.Isotropic
end

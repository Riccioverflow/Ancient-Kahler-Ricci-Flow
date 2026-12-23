import FullKRF.AxisPlane
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # Infinitesimal rotations normal to the real span of a complex null plane -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
namespace AncientKRF.Paper.Isotropic
namespace ComplexStructure
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → V → V → V → ℝ} {P Q : Module.End ℝ V} {a b : V} {r : ℝ}

variable {u v : V × V} {D : LinearMap.BilinForm ℝ V}

/-- Variation of the real equation under an infinitesimal rotation. -/
def TangentRow (T : V → V → V → V → ℝ) (u v : V × V) (P : Module.End ℝ V) : Prop :=
  ∀ p q, T (P u.1) v.1 p q + T u.1 (P v.1) p q =
    T (P u.2) v.2 p q + T u.2 (P v.2) p q

theorem realPart_eval (u v : V × V) (z : Four) :
    realPart u v z = z 0 • u.1 + (-z 1) • u.2 + z 2 • v.1 + (-z 3) • v.2 := by
  simp [realPart,plane,rot]

theorem TangentRow.pure (ht : TangentRow T u v P) (h : Positive T)
    (hi : Function.Injective (realPart u v)) (hp : ∀ x : V, x ≠ 0 → 0 < D x x)
    (y : V) (hy : ∀ z, D (realPart u v z) y = 0)
    (hm : ∀ z, ∃ a : ℝ, a • y = P (realPart u v z)) :
    ∀ z, P (realPart u v z) = 0 := by
  by_cases hy' : y = 0
  · intro z
    obtain ⟨a,ha⟩ := hm z
    rw [← ha,hy',smul_zero]
  obtain ⟨a,ha⟩ := hm ![1,0,0,0]
  obtain ⟨b,hb⟩ := hm ![0,-1,0,0]
  obtain ⟨c,hc⟩ := hm ![0,0,1,0]
  obtain ⟨d,hd⟩ := hm ![0,0,0,-1]
  simp [realPart_eval] at ha hb hc hd
  let r : Four := ![c,d,-a,-b]
  have hr (p q : V) : T (realPart u v r) y p q = 0 := by
    have hh := ht p q
    rw [← ha,← hb,← hc,← hd,h.alg.smul_left,h.alg.smul_left,h.alg.anti_first u.1,
      h.alg.anti_first u.2,h.alg.smul_left,h.alg.smul_left] at hh
    rw [realPart_eval]
    change T (c • u.1 + (-d) • u.2 + (-a) • v.1 + (- -b) • v.2) y p q = 0
    simp only [h.alg.add_left,h.alg.smul_left,
      h.alg.anti_first u.1 y,h.alg.anti_first u.2 y,h.alg.anti_first v.1 y,h.alg.anti_first v.2 y]
    linarith
  obtain ⟨s,hs⟩ := h.multiple hy' (hr _ _)
  have hz := hy r
  rw [← hs,map_smul,LinearMap.smul_apply,smul_eq_mul] at hz
  have hs' := (mul_eq_zero.mp hz).resolve_right (hp y hy').ne'
  have h₀ : r = 0 := hi (by rw [← hs,hs',zero_smul,map_zero])
  have h1 := congrFun h₀ 0
  have h2 := congrFun h₀ 1
  have h3 := congrFun h₀ 2
  have h4 := congrFun h₀ 3
  simp [r] at h1 h2 h3 h4
  intro z
  simp [realPart_eval,← ha,← hb,← hc,← hd,h1,h2,h3,h4]

theorem TangentRow.vanish [FiniteDimensional ℝ V] (ht : TangentRow T u v P)
    (h : Positive T) (hi : Function.Injective (realPart u v))
    (hp : ∀ x : V, x ≠ 0 → 0 < D x x)
    (hs : ∀ a b, D a b = D b a)
    (hk : ∀ a b, D (P a) b = -D a (P b))
    (hd : Module.finrank ℝ V = 5)
    (he : ∀ z w, D (realPart u v z) (P (realPart u v w)) = 0) : P = 0 := by
  let W := LinearMap.range (realPart u v)
  have hn : D.Nondegenerate := by
    constructor <;> intro x hx <;> by_contra ha <;> exact (hp x ha).ne' (hx x)
  have hf : Module.finrank ℝ W = 4 := by
    have ee := (LinearEquiv.ofInjective (realPart u v) hi).finrank_eq
    simpa [Four] using ee.symm
  have hdim : Module.finrank ℝ (D.orthogonal W) ≤ 1 := by
    rw [LinearMap.BilinForm.finrank_orthogonal hn,hf,hd]
  obtain ⟨y,hy⟩ := finrank_le_one_iff.mp hdim
  have hl (a : V) (ha : ∀ z, D (realPart u v z) a = 0) :
      ∃ s : ℝ, s • (y : V) = a := by
    have ha' : a ∈ D.orthogonal W := by rintro _ ⟨z,rfl⟩; exact ha z
    obtain ⟨s,hs⟩ := hy ⟨a,ha'⟩
    exact ⟨s,congrArg Subtype.val hs⟩
  have hz := ht.pure h hi hp y (fun z => y.property _ ⟨z,rfl⟩)
    (fun w => hl _ (fun z => he z w))
  have hu (a : V) : ∃ s : ℝ, s • (y : V) = P a := by
    apply hl
    intro z
    rw [← neg_eq_zero,← hk,hz,map_zero,LinearMap.zero_apply]
  have hq (a : V) : D (P a) a = 0 := by
    have hh := hk a a
    rw [hs a] at hh
    linarith
  have hy₀ : P y = 0 := by
    by_contra ha
    obtain ⟨s,hr⟩ := hu y
    apply (hp _ ha).ne'
    rw [congrArg (D (P y)) hr.symm]
    rw [map_smul,hq,smul_zero]
  ext a
  change P a = 0
  by_contra ha
  obtain ⟨s,hr⟩ := hu a
  apply (hp _ ha).ne'
  rw [hk a (P a)]
  simp [← hr,hy₀]

end ComplexStructure
end AncientKRF.Paper.Isotropic
end

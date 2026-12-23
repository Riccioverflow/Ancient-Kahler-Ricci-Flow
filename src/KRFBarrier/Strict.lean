import KRFBarrier.Slab

/-! # The exact lower bound required at a first zero. -/
noncomputable section
namespace AncientKRF.Harnack
open Set

def deltaHeat (ε L a t ρ r : ℝ) : ℝ :=
  (L * deltaFactor ε L a t - 2 * (t-a)⁻¹^3 * psi ε L a t) * ρ +
    deltaFactor ε L a t * r

def weightHeat (ε L a t ρ r x H : ℝ) : ℝ :=
  deltaHeat ε L a t ρ r + 2 * (t-a)⁻¹ * (deltaFactor ε L a t * ρ) +
    L * psi ε L a t * x - 2 * psi ε L a t * H

namespace TestSystem
variable {M E : Type*} [TopologicalSpace M] {T : M → Type*}
  [∀ x, AddCommGroup (T x)] [∀ x, Module ℝ (T x)]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : TestSystem T} {ρ : ℝ → M → ℝ} {ε L a b C K t H r : ℝ}

theorem Slab.strict (s : Slab E F ρ ε L a b C) (ht : t ∈ Ioc a b)
    {x : M} {w z : T x} (h : F.FirstTouch ρ ε L a t x w z)
    (k : Compatible (F.D t x) (F.J x))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → T x)
    (he : ∀ i j, F.g t x (e i) (e j) = if i = j then 1 else 0) (hj : SkewFrame e (F.J x))
    {X X' Y : ι → ℝ} (hx : Represents e X w) (hx' : Represents e X' (F.J x w))
    (hy : Represents e Y z)
    (hh : H ≤ C * (1 + (t-a)⁻¹^2)) (hk : 0 ≤ K) (hr : -K * ρ t x ≤ r)
    (hl : 27 * Fintype.card ι * C + 2*C < L-K) :
    0 < (F.D t x).exactBlock e X Y + (F.D t x).exactBlock e X' Y +
      weightHeat ε L a t (ρ t x) r (F.g t x z z) H := by
  have hp := s.he.trans_le (psi_lower s.he s.hl ht.1.le)
  have hrho := s.lower t ht.1 x
  have hd : psi ε L a t * (1 + (t-a)⁻¹^2) ≤ deltaFactor ε L a t * ρ t x :=
    le_mul_of_one_le_right (by positivity) hrho
  have hδ : (L-K) * (deltaFactor ε L a t * ρ t x) ≤
      deltaHeat ε L a t (ρ t x) r + 2 * (t-a)⁻¹ * (deltaFactor ε L a t * ρ t x) :=
    deltaFactor_heat s.he ht.1 hrho hr
  have hψ := mul_le_mul_of_nonneg_right (sub_le_self L hk) hp.le
  have c := (s.bounds t ⟨ht.1,ht.2.trans (by linarith)⟩ x).positive
    (F.euclidean t x) k h.2.1 h.1 he hj hx hx' hy hp hd hh hl hδ hψ
  unfold weightHeat
  linarith only [c]

variable [T2Space M] [ProperSpace E]

/-- This abstract lemma takes a first-contact exclusion. A geometric
application must still produce the test jets and verify their heat equation. -/
theorem Slab.nonneg (s : Slab E F ρ ε L a b C)
    (exclude : ∀ t ∈ Ioc a b, ∀ x w z, ¬F.FirstTouch ρ ε L a t x w z)
    (t : ℝ) (ht : t ∈ Ioc a b) (x : M) (w z : T x) : 0 ≤ F.test ρ ε L a t x w z := by
  by_contra! h
  have ne : w ≠ 0 := by
    intro h0
    have k := F.scale ρ ε L a t x 0 w z
    rw [zero_smul,zero_pow (by norm_num : 2 ≠ 0),zero_mul,← h0] at k
    exact h.ne k
  obtain ⟨u,hu,y,v,q,hq⟩ := s.first ⟨(t,x),ht,w,z,ne,h.le⟩
  exact exclude u hu y v q hq

end TestSystem
end AncientKRF.Harnack

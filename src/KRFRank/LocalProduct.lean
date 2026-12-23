import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-! # Local products and transport along chains in one of the two leaves -/
noncomputable section
open Set Filter
open scoped Topology

namespace AncientKRF.Rectangles
variable {X : Type*} [MetricSpace X] {r : ℝ} {m : X → X → X}
  {x y z w : X} {f g : X → X}


structure LocalProduct (r : ℝ) (m : X → X → X) : Prop where
  pos : 0 < r
  diag : ∀ x, m x x = x
  left : ∀ {p x y z}, dist x p < 4*r → dist y p < 4*r → dist z p < 4*r →
    dist (m x z) (m y z) ≤ dist x y
  right : ∀ {p x y z}, dist x p < 4*r → dist y p < 4*r → dist z p < 4*r →
    dist (m z x) (m z y) ≤ dist x y
  rectangle : ∀ {p x y z w}, dist x p < 4*r → dist y p < 4*r →
    dist z p < 4*r → dist w p < 4*r → m (m x y) (m z w) = m x w

theorem LocalProduct.swap (h : LocalProduct r m) : LocalProduct r (Function.swap m) where
  pos := h.pos
  diag := h.diag
  left := fun a b c => h.right a b c
  right := fun a b c => h.left a b c
  rectangle := fun a b c d => h.rectangle d c b a

theorem LocalProduct.small (h : LocalProduct r m) (x : X) : dist x x < 4*r := by
  rw [dist_self]
  linarith only [h.pos]

theorem LocalProduct.left_absorb (h : LocalProduct r m) {p : X}
    (hx : dist x p < 4*r) (hy : dist y p < 4*r) (hz : dist z p < 4*r) :
    m (m x y) z = m x z := by
  simpa only [h.diag] using h.rectangle hx hy hz hz

theorem LocalProduct.right_absorb (h : LocalProduct r m) {p : X}
    (hx : dist x p < 4*r) (hy : dist y p < 4*r) (hz : dist z p < 4*r) :
    m x (m y z) = m x z := by
  simpa only [h.diag] using h.rectangle hx hx hy hz

theorem LocalProduct.bound (h : LocalProduct r m) {p : X}
    (hx : dist x p < 4*r) (hy : dist y p < 4*r) :
    dist (m x y) p ≤ dist x p + dist y p := by
  have hl := h.left hx (h.small p) hy
  have hr := h.right hy (h.small p) (h.small p)
  rw [h.diag] at hr
  exact (dist_triangle _ (m p y) _).trans (add_le_add hl hr)

/-- Starting with projection to the plaque through x, change the second
coordinate by a chain of steps of length less than r. -/
inductive Slide (r : ℝ) (m : X → X → X) (x : X) : (X → X) → Prop
  | start : Slide r m x (fun z => m z x)
  | step {f : X → X} (s : Slide r m x f) (q : X) (hq : dist (f x) q < r)
      (hv : m (f x) q = q) : Slide r m x (fun z => m (f z) q)

theorem Slide.bound (s : Slide r m x f) (h : LocalProduct r m)
    (hy : dist y x < 2*r) :
    dist (f y) (f x) ≤ dist y x ∧ m (f y) (f x) = f y := by
  have hy' : dist y x < 4*r := by linarith only [hy,h.pos]
  induction s with
  | start =>
    refine ⟨h.left hy' (h.small x) (h.small x),?_⟩
    exact h.rectangle hy' (h.small x) (h.small x) (h.small x)
  | @step f s q hq hv ih =>
    have hf : dist (f y) (f x) < 4*r := ih.1.trans_lt hy'
    have he : dist q (f x) < 4*r := by rw [dist_comm]; linarith only [hq,h.pos]
    exact ⟨(h.left hf (h.small _) he).trans ih.1,h.rectangle hf he (h.small _) he⟩

theorem Slide.lipschitz (s : Slide r m x f) (h : LocalProduct r m)
    (hy : dist y x < 2*r) (hz : dist z x < 2*r) : dist (f y) (f z) ≤ dist y z := by
  induction s with
  | start =>
    exact h.left (by linarith [h.pos] : dist y x < 4*r)
      (by linarith [h.pos]) (h.small x)
  | @step f s q hq hv ih =>
    have hf : dist (f y) (f x) < 4*r := (s.bound h hy).1.trans_lt (by linarith [h.pos])
    have hg : dist (f z) (f x) < 4*r := (s.bound h hz).1.trans_lt (by linarith [h.pos])
    exact (h.left hf hg (by rw [dist_comm]; linarith only [hq,h.pos])).trans ih

theorem Slide.rebase (s : Slide r m x f) (h : LocalProduct r m)
    (hy : dist y x < r) : ∃ g, Slide r m y g ∧ g =ᶠ[𝓝 y] f := by
  have hy' : dist y x < 4*r := by linarith only [hy,h.pos]
  have hz : ∀ᶠ z in 𝓝 y, dist z x < 2*r :=
    Metric.isOpen_ball.mem_nhds (show y ∈ Metric.ball x (2*r) by
      rw [Metric.mem_ball]; linarith only [hy,h.pos])
  induction s with
  | start =>
    refine ⟨_,Slide.start.step (m y x) ?_ ?_,?_⟩
    · have hxy := h.right hy' (h.small x) hy'
      exact hxy.trans_lt hy
    · rw [h.diag]
      exact h.right_absorb hy' hy' (h.small x)
    · filter_upwards [hz] with z hzx
      exact h.rectangle (by linarith only [hzx,h.pos]) hy' hy' (h.small x)
  | @step f s q hq hv ih =>
    obtain ⟨g,hg,he⟩ := ih
    have hq' : dist q (f x) < 4*r := by rw [dist_comm]; linarith only [hq,h.pos]
    obtain ⟨hf,hm⟩ := s.bound h (show dist y x < 2*r by linarith [h.pos])
    have hf' := hf.trans_lt hy'
    refine ⟨_,hg.step (m (f y) q) ?_ ?_,?_⟩
    · rw [he.eq_of_nhds]
      have hd := h.right (h.small _) hq' hf'
      rw [hm] at hd
      exact hd.trans_lt hq
    · rw [he.eq_of_nhds]
      exact h.right_absorb hf' hf' hq'
    · filter_upwards [hz,he] with z hzx hez
      rw [hez]
      exact h.right_absorb ((s.bound h hzx).1.trans_lt (by linarith only [hzx,h.pos])) hf' hq'

end AncientKRF.Rectangles
end

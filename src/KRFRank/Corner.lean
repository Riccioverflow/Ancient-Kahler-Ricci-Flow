import KRFRank.LocalProduct
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-! # Continuation of each component of the local exchange on a product of balls -/
noncomputable section
open Set Filter
open scoped Topology

namespace AncientKRF.Rectangles
variable {X : Type*} [MetricSpace X] {r : ℝ} {m : X → X → X}
  {x y z w : X} {f g : X → X}


variable {p q : X × X} {a b : X × X → X} {F G : X × X → X × X}


def Corner (r : ℝ) (m : X → X → X) (p : X × X) (a : X × X → X) : Prop :=
  ∃ f g, Slide r m p.1 f ∧ Slide r (Function.swap m) p.2 g ∧ f p.1 = g p.2 ∧
    a =ᶠ[𝓝 p] fun z => m (f z.1) (g z.2)

def Pair (r : ℝ) (m : X → X → X) (p : X × X) (F : X × X → X × X) : Prop :=
  Corner r m p (Prod.fst ∘ F) ∧ Corner r (Function.swap m) p (Prod.snd ∘ F)

theorem Corner.start (h : LocalProduct r m) (x : X) :
    Corner r m (x,x) (fun z => m z.1 z.2) := by
  refine ⟨_,_,.start,.start,rfl,?_⟩
  have hp : 0 < 4*r := by linarith [h.pos]
  filter_upwards [Metric.ball_mem_nhds (x,x) hp] with z hz
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hz
  exact (h.rectangle hz.1 (h.small x) (h.small x) hz.2).symm

theorem Slide.shift (s : Slide r m x f) (h : LocalProduct r m)
    (hy : dist y x < r) (hz : dist (f y) z < r) :
    ∃ g, Slide r m y g ∧ g y = m (f y) z ∧
      g =ᶠ[𝓝 y] fun t => m (f t) (m (f y) z) := by
  obtain ⟨k,hk,he⟩ := s.rebase h hy
  have hz' : dist z (f y) < 4*r := by rw [dist_comm]; linarith only [hz,h.pos]
  have hv : m (k y) (m (f y) z) = m (f y) z := by
    rw [he.eq_of_nhds]
    exact h.right_absorb (h.small _) (h.small _) hz'
  refine ⟨_,hk.step _ ?_ hv,hv,?_⟩
  · have hn := h.right (h.small _) hz' (h.small _)
    rw [h.diag] at hn
    rw [he.eq_of_nhds]
    exact hn.trans_lt hz
  filter_upwards [he] with t ht
  rw [ht]

theorem Corner.extend (ha : Corner r m p a) (h : LocalProduct r m) :
    ∃ b, a =ᶠ[𝓝 p] b ∧ ∀ q ∈ Metric.ball p (r/4), Corner r m q b := by
  obtain ⟨f,g,hf,hg,he,hab⟩ := ha
  refine ⟨_,hab,?_⟩
  intro q hq
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hq
  have hl {t : X} (ht : dist t p.1 < r/4) : dist (f t) (f p.1) < r/4 :=
    (hf.bound h (by linarith only [ht,h.pos])).1.trans_lt ht
  have hr {t : X} (ht : dist t p.2 < r/4) : dist (g t) (f p.1) < r/4 := by
    rw [he]
    exact (hg.bound h.swap (by linarith only [ht,h.pos])).1.trans_lt ht
  have hh : dist (f q.1) (g q.2) < r := by
    linarith only [hl hq.1,hr hq.2,h.pos,dist_triangle_right (f q.1) (g q.2) (f p.1)]
  obtain ⟨u,hu,huq,hu'⟩ := hf.shift h (by linarith only [hq.1,h.pos]) hh
  obtain ⟨v,hv,hvq,hv'⟩ := hg.shift h.swap (by linarith only [hq.2,h.pos])
    (show dist (g q.2) (f q.1) < r by rw [dist_comm]; exact hh)
  refine ⟨u,v,hu,hv,huq.trans hvq.symm,?_⟩
  have hs {t : X} (ht : dist t (f p.1) < r/4) : dist t (f p.1) < 4*r := by
    linarith only [ht,h.pos]
  have hd : dist (m (f q.1) (g q.2)) (f p.1) < 4*r :=
    (h.bound (hs (hl hq.1)) (hs (hr hq.2))).trans_lt (by linarith only [hl hq.1,hr hq.2,h.pos])
  have hw : q ∈ Metric.ball p (r/4) := by rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]; exact hq
  filter_upwards [Metric.isOpen_ball.mem_nhds hw,hu'.comp_tendsto (continuous_fst.tendsto q),
    hv'.comp_tendsto (continuous_snd.tendsto q)] with w hw' hu'' hv''
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hw'
  simp only [Function.comp_apply,Function.swap] at hu'' hv''
  rw [hu'',hv'']
  exact (h.rectangle (hs (hl hw'.1)) hd hd (hs (hr hw'.2))).symm

end AncientKRF.Rectangles
end

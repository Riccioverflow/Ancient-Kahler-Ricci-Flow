import KRFRank.Corner

/-! # Local identities for any representative of a rectangular germ -/
noncomputable section
open Set Filter
open scoped Topology

namespace AncientKRF.Rectangles
variable {X : Type*} [MetricSpace X] {r : ℝ} {m : X → X → X}
  {x y z w : X} {f g : X → X}



def exchange (m : X → X → X) (z : X × X) := (m z.1 z.2,m z.2 z.1)

def transpose {Y : Type*} (z : (Y × Y) × (Y × Y)) :=
  ((z.1.1,z.2.1),(z.1.2,z.2.2))

def reverseLast {Y : Type*} (z : (Y × Y) × (Y × Y)) :=
  (z.1,z.2.swap)

def rows (m : X → X → X) := Prod.map (exchange m) (exchange m)

structure RectangleLaw (m : X → X → X) : Prop where
  diag : ∀ x, m x x = x
  rect : ∀ x y z w, m (m x y) (m z w) = m x w

variable {p : X} {n : X → X → X}

theorem LocalProduct.agree (h : LocalProduct r m)
    (he : exchange m =ᶠ[𝓝 (p,p)] exchange n) :
    ∃ s > (0:ℝ), (∀ x, dist x p < s → n x x = x) ∧
      ∀ x y z w, dist x p < s → dist y p < s → dist z p < s → dist w p < s →
        n (n x y) (n z w) = n x w := by
  obtain ⟨δ,hδ,he'⟩ := Metric.mem_nhds_iff.mp he
  have hk {x y} (hx : dist x p < δ) (hy : dist y p < δ) : n x y = m x y :=
    (congrArg Prod.fst (show exchange m (x,y) = exchange n (x,y) from
      he' (by rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]; exact ⟨hx,hy⟩))).symm
  let s := min r (δ/2)
  have hs {x} (hx : dist x p < s) : dist x p < δ ∧ dist x p < 4*r := by
    obtain ⟨ha,hb⟩ := lt_min_iff.mp hx
    constructor <;> linarith [h.pos]
  have hm {x y} (hx : dist x p < s) (hy : dist y p < s) : dist (m x y) p < δ :=
    (h.bound (hs hx).2 (hs hy).2).trans_lt
      (by linarith only [(lt_min_iff.mp hx).2,(lt_min_iff.mp hy).2])
  refine ⟨s,lt_min h.pos (half_pos hδ),fun x hx => (hk (hs hx).1 (hs hx).1).trans (h.diag x),?_⟩
  intro x y z w hx hy hz hw
  rw [hk (hs hx).1 (hs hy).1,hk (hs hz).1 (hs hw).1,hk (hm hx hy) (hm hz hw),
    hk (hs hx).1 (hs hw).1]
  exact h.rectangle (hs hx).2 (hs hy).2 (hs hz).2 (hs hw).2

theorem LocalProduct.permute (h : LocalProduct r m)
    (he : exchange m =ᶠ[𝓝 (p,p)] exchange n) :
    (exchange n ∘ exchange n =ᶠ[𝓝 (p,p)] id) ∧
    (transpose ∘ rows n ∘ transpose ∘ rows n =ᶠ[𝓝 ((p,p),(p,p))]
      reverseLast ∘ transpose ∘ rows n ∘ transpose ∘ reverseLast) := by
  obtain ⟨s,hs,hd,hr⟩ := h.agree he
  constructor
  · filter_upwards [Metric.ball_mem_nhds (p,p) hs] with z hz
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hz
    exact Prod.ext ((hr _ _ _ _ hz.1 hz.2 hz.2 hz.1).trans (hd _ hz.1))
      ((hr _ _ _ _ hz.2 hz.1 hz.1 hz.2).trans (hd _ hz.2))
  filter_upwards [Metric.ball_mem_nhds ((p,p),(p,p)) hs] with z hz
  simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hz
  obtain ⟨⟨hx,hy⟩,hz,hw⟩ := hz
  exact Prod.ext (Prod.ext (hr _ _ _ _ hx hy hz hw) (hr _ _ _ _ hy hx hw hz))
    (Prod.ext (hr _ _ _ _ hz hw hx hy) (hr _ _ _ _ hw hz hy hx))

end AncientKRF.Rectangles
end

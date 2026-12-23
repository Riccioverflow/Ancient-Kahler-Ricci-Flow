import KRFRank.Corner
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! # Paired continuations on the square of a simply connected space -/
noncomputable section
open Set Filter
open scoped Topology

namespace AncientKRF.Rectangles
variable {X : Type*} [MetricSpace X] {r : ℝ} {m : X → X → X}
  {x y z w : X} {f g : X → X}


variable {p q : X × X} {a b : X × X → X} {F G : X × X → X × X}


theorem Corner.congr (ha : Corner r m p a) (hab : a =ᶠ[𝓝 p] b) : Corner r m p b := by
  obtain ⟨f,g,hf,hg,he,hh⟩ := ha
  exact ⟨f,g,hf,hg,he,hab.symm.trans hh⟩

theorem Pair.congr (hF : Pair r m p F) (hFG : F =ᶠ[𝓝 p] G) : Pair r m p G :=
  ⟨hF.1.congr (hFG.mono fun _ h => congrArg Prod.fst h),
   hF.2.congr (hFG.mono fun _ h => congrArg Prod.snd h)⟩

theorem Pair.start (h : LocalProduct r m) (x : X) :
    Pair r m (x,x) (fun z => (m z.1 z.2,m z.2 z.1)) :=
  ⟨Corner.start h x,Corner.start h.swap x⟩

theorem Pair.extend (hF : Pair r m p F) (h : LocalProduct r m) :
    ∃ G, F =ᶠ[𝓝 p] G ∧ ∀ q ∈ Metric.ball p (r/4), Pair r m q G := by
  obtain ⟨a,ha,h₁⟩ := hF.1.extend h
  obtain ⟨b,hb,h₂⟩ := hF.2.extend h.swap
  refine ⟨fun z => (a z,b z),?_,fun z hz => ⟨h₁ _ hz,h₂ _ hz⟩⟩
  filter_upwards [ha,hb] with z hx hy
  exact Prod.ext hx hy

theorem simply_square [SimplyConnectedSpace X] : SimplyConnectedSpace (X × X) := by
  refine simply_connected_iff_paths_homotopic.mpr ⟨inferInstance,fun x y => ⟨fun f g => ?_⟩⟩
  open Path.Homotopic in
    exact (prod_projLeft_projRight f).symm.trans
      ((congrArg₂ Path.Homotopic.prod (Subsingleton.elim (projLeft f) (projLeft g))
        (Subsingleton.elim (projRight f) (projRight g))).trans (prod_projLeft_projRight g))

end AncientKRF.Rectangles
end

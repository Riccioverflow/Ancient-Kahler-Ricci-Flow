import FullKRF.SimonsNormal
import FullKRF.SimonsTensors

/-! # Stability of the kernel of restriction and mixed curvature endomorphisms -/
noncomputable section
namespace AncientKRF.Paper.Simons
open Rigidity CurvatureTrace
open scoped RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "EndV" => Module.End ℝ V
local notation "𝓡" => Rigidity.Operator V
variable {H : Submodule ℝ (Module.End ℝ V)}
    {R T : Rigidity.Operator V} {A B : Module.End ℝ V} {x y z w : V}
    {U : Submodule ℝ (Rigidity.Operator V)} {E : Submodule ℝ V}


theorem Family.restrict_kernel (h : Family H U) (hs : System H) (x : V) :
    Family H (kernelOn U (normal H x)) := by
  refine ⟨fun _ hR => h.good hR.1,?_⟩
  rintro A ha R ⟨hr,he⟩
  have hh := h.good hr
  have hd := h.stable ha hr
  refine ⟨hd,(h.good hd).silent hs ?_⟩
  intro a ha' b hb c hc d hd'
  rw [act_inner hs ha,he ha' hb hc,inner_zero_left,hh.swap (A a),hh.swap a (A b),
    he hc hd' ha',inner_zero_left]
  have hv {u v w : V} (hu : u ∈ normal H x) (hv : v ∈ normal H x)
      (hw : w ∈ normal H x) (t : V) : ⟪R u v t,w⟫ = 0 := by
    rw [hs.skew (hh.mem _ _),he hu hv hw,inner_zero_right,neg_zero]
  rw [hv ha' hb hd',hv hc hd' hb]
  ring

theorem Family.mixed (h : Family H U) (hs : System H) (hr : R ∈ U)
    (ht : Curvature H T) (hy : y ∈ normal H x) (hz : z ∈ (normal H x)ᗮ) :
    act (T y z) R ∈ kernelOn U (normal H x) := by
  have hd := h.stable (ht.mem y z) hr
  have hh := h.good hr
  refine ⟨hd,(h.good hd).silent hs ?_⟩
  intro a ha b hb c hc d hd'
  rw [act_inner hs (ht.mem y z),hh.swap (T y z a),hh.swap a (T y z b)]
  have h₁ {u v w p : V} (hu : u ∈ normal H x) (hv : v ∈ normal H x)
      (hw : w ∈ normal H x) (hp : p ∈ normal H x) : ⟪R u v w,T y z p⟫ = 0 := by
    rw [real_inner_comm]
    exact ht.mixed hs hy hz hp (hh.normal_stable hs hu hv hw)
  have h₂ {u v w p : V} (hu : u ∈ normal H x) (hv : v ∈ normal H x)
      (hw : w ∈ normal H x) (hp : p ∈ normal H x) : ⟪R u v (T y z p),w⟫ = 0 := by
    rw [hs.skew (hh.mem u v),ht.mixed hs hy hz hp (hh.normal_stable hs hu hv hw),neg_zero]
  rw [h₁ ha hb hc hd',h₂ ha hb hd' hc,h₂ hc hd' hb ha,h₁ hc hd' ha hb]
  ring

theorem kernelOn_lt (hr : R ∈ U) (he : ¬ Silent R E) : kernelOn U E < U :=
  lt_of_le_not_ge (fun _ h => h.1) fun h => he (h hr).2


end AncientKRF.Paper.Simons
end

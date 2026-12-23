import FullKRF.CurvatureProjection

/-! # Tangent metrics, endomorphisms and curvature on a common vector space along a sequence -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
open LinearMap CurvatureTrace
namespace Rigidity

set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {l : Filter ℕ}

structure Jet (V : Type*) [AddCommGroup V] [Module ℝ V] where
  B : LinearMap.BilinForm ℝ V
  symm : ∀ x y, B x y = B y x
  nn : ∀ x, 0 ≤ B x x
  J : Module.End ℝ V
  R : Operator V

namespace Jet

def Q (g : Jet V) (v : V) := g.B v v

theorem polar (g : Jet V) (x y : V) :
    g.Q (x+y) - g.Q x - g.Q y = 2*g.B x y := by
  simp only [Q,map_add,LinearMap.add_apply,g.symm y x]
  ring

theorem plus (g : Jet V) (x y : V) :
    g.Q (x+y) ≤ 2*g.Q x + 2*g.Q y := by
  have h := g.nn (x-y)
  simp only [Q,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply] at h ⊢
  linarith only [h]

theorem neg (g : Jet V) (x : V) : g.Q (-x) = g.Q x := by
  simp only [Q,map_neg,LinearMap.neg_apply,neg_neg]

def Bounded (g : ℕ → Jet V) (l : Filter ℕ) (v : ℕ → V) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, (g i).Q (v i) ≤ C

def Null (g : ℕ → Jet V) (l : Filter ℕ) (v : ℕ → V) : Prop :=
  Tendsto (fun i => (g i).Q (v i)) l (𝓝 0)

variable {g h k : ℕ → Jet V} {v w : ℕ → V}

theorem Bounded.add (hv : Bounded g l v) (hw : Bounded g l w) :
    Bounded g l (fun i => v i + w i) := by
  obtain ⟨A,ha,hA⟩ := hv
  obtain ⟨B,hb,hB⟩ := hw
  refine ⟨2*A+2*B,by positivity,?_⟩
  filter_upwards [hA,hB] with i hi hj
  exact ((g i).plus (v i) (w i)).trans (by gcongr)

theorem Null.bounded (hv : Null g l v) : Bounded g l v :=
  ⟨1,zero_le_one,hv.eventually (ge_mem_nhds zero_lt_one)⟩

theorem Null.neg (hv : Null g l v) : Null g l (fun i => -v i) := by
  simpa only [Null,Jet.neg] using (show Null g l v from hv)

theorem Null.add (hv : Null g l v) (hw : Null g l w) :
    Null g l (fun i => v i + w i) := by
  have h := (Tendsto.const_mul (2:ℝ) hv).add (Tendsto.const_mul (2:ℝ) hw)
  rw [mul_zero,add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun i => (g i).nn _) (fun i => (g i).plus _ _)

structure Related (g h : ℕ → Jet V) (l : Filter ℕ) : Prop where
  bounded : ∀ v, Bounded g l v ↔ Bounded h l v
  metric : ∀ v, Bounded g l v →
    Tendsto (fun i => (h i).Q (v i) - (g i).Q (v i)) l (𝓝 0)
  hol : ∀ v, Bounded g l v → Null g l (fun i => (h i).J (v i) - (g i).J (v i))
  curv : ∀ u v w, Bounded g l u → Bounded g l v → Bounded g l w →
    Null g l (fun i => (h i).R (u i) (v i) (w i) - (g i).R (u i) (v i) (w i))


end Jet
end Rigidity

end Paper
end AncientKRF
end

import FullKRF.ConePlanes
import FullKRF.ConeFloor

/-! # Compactness for bounded complex curvature arrays -/
noncomputable section
namespace AncientKRF.Paper.Isotropic.Pinching
open Filter Set Topology Matrix
open scoped ComplexConjugate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Entries (ι : Type*) := ι → ι → ι → ι → ℂ

def entries (R : Form ι) : Entries ι := fun i j k l =>
  R.eval (unit i) (unit j) (unit k) (unit l)

def expand (A : Entries ι) (a b c d : Vec ι) : ℂ :=
  ∑ i, a i * ∑ j, b j * ∑ k, c k * ∑ l, A i j k l * d l

theorem expand_entries (R : Form ι) (a b c d : Vec ι) :
    expand (entries R) a b c d = R.eval a b c d := by
  have h₁ (a b c d : Vec ι) : (∑ i, a i * R.eval (unit i) b c d) = R.eval a b c d :=
    dot_linear ⟨⟨fun v => R.eval v b c d,fun _ _ => R.add₁ ..⟩,fun _ _ => R.smul₁ ..⟩ a
  have h₃ (a b c d : Vec ι) : (∑ k, c k * R.eval a b (unit k) d) = R.eval a b c d :=
    dot_linear ⟨⟨fun v => R.eval a b v d,fun _ _ => R.add₃ ..⟩,fun _ _ => R.smul₃ ..⟩ c
  simp only [expand,entries,R.row₄,h₃,R.row₂,h₁]

def FormLimit (S : ℕ → Form ι) (R : Form ι) :=
  ∀ ⦃a b c d : ℕ → Vec ι⦄ ⦃x y z w : Vec ι⦄,
    Tendsto a atTop (𝓝 x) → Tendsto b atTop (𝓝 y) →
    Tendsto c atTop (𝓝 z) → Tendsto d atTop (𝓝 w) →
    Tendsto (fun k => (S k).eval (a k) (b k) (c k) (d k)) atTop (𝓝 (R.eval x y z w))

theorem limit_of_entries {S : ℕ → Form ι} {A : Entries ι}
    (h : Tendsto (fun k => entries (S k)) atTop (𝓝 A)) : ∃ R, FormLimit S R := by
  have hs {a b c d : ℕ → Vec ι} {x y z w : Vec ι}
      (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y))
      (hc : Tendsto c atTop (𝓝 z)) (hd : Tendsto d atTop (𝓝 w)) :
      Tendsto (fun k => (S k).eval (a k) (b k) (c k) (d k)) atTop (𝓝 (expand A x y z w)) := by
    simp_rw [← expand_entries]
    unfold expand
    refine tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp ha i).mul ?_
    refine tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.mp hb j).mul ?_
    refine tendsto_finsetSum _ fun k _ => (tendsto_pi_nhds.mp hc k).mul ?_
    refine tendsto_finsetSum _ fun l _ => Tendsto.mul ?_ (tendsto_pi_nhds.mp hd l)
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j) k) l
  have ht (a b c d : Vec ι) :
      Tendsto (fun k => (S k).eval a b c d) atTop (𝓝 (expand A a b c d)) :=
    hs tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
  refine ⟨⟨expand A,?_,?_,?_,?_,?_⟩,fun _ _ _ _ _ _ _ _ => hs⟩
  · intro a a' b c d
    exact tendsto_nhds_unique_of_eventuallyEq (ht _ _ _ _) ((ht a b c d).add (ht a' b c d))
      (.of_forall fun i => (S i).add₁ ..)
  · intro r a b c d
    exact tendsto_nhds_unique_of_eventuallyEq (ht _ _ _ _)
      (tendsto_const_nhds.mul (ht a b c d)) (.of_forall fun i => (S i).smul₁ ..)
  · intro a b c d
    exact tendsto_nhds_unique_of_eventuallyEq (ht _ _ _ _) (ht b a c d).neg
      (.of_forall fun i => (S i).skew ..)
  · intro a b c d
    exact tendsto_nhds_unique_of_eventuallyEq (ht _ _ _ _) (ht c d a b)
      (.of_forall fun i => (S i).swap ..)
  intro a b c d
  exact tendsto_nhds_unique_of_eventuallyEq (ht a b c d).star (ht _ _ _ _)
    (.of_forall fun i => (S i).real ..)

theorem compact_entries {S : ℕ → Form ι} {L : ℝ} (hL : 0 ≤ L)
    (hs : ∀ k i j p q, ‖entries (S k) i j p q‖ ≤ L) :
    ∃ (R : Form ι) (φ : ℕ → ℕ), StrictMono φ ∧ FormLimit (S ∘ φ) R := by
  have hb (k : ℕ) : entries (S k) ∈ Metric.closedBall (0 : Entries ι) L := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hL).mpr fun i =>
      (pi_norm_le_iff_of_nonneg hL).mpr fun j =>
      (pi_norm_le_iff_of_nonneg hL).mpr fun p =>
      (pi_norm_le_iff_of_nonneg hL).mpr (hs k i j p)
  obtain ⟨A,_,φ,hφ,ha⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  obtain ⟨R,hR⟩ := limit_of_entries (S := S ∘ φ) ha
  exact ⟨R,φ,hφ,hR⟩

end AncientKRF.Paper.Isotropic.Pinching
end

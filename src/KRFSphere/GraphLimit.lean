import KRFSphere.Iteration
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Smooth iterates and convergence in the two charts -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F}

variable {g : ℂ → F} {A B : ℂ × Jet F → F} {r : ℝ}

variable [CompleteSpace F]

theorem Compatible.iterates (h : Compatible A B) :
    ∃ X : ℕ → Graph F, X 0 = initial ∧
      ∀ i, Next A B (X i) (X (i+1)) ∧ Near (X (i+1)) (X i) ((1/2:ℝ)^i) := by
  choose T ht using h.next
  let X := fun i : ℕ => (T^[i]) initial
  have hX (i : ℕ) : Next A B (X i) (X (i+1)) := by
    unfold X
    rw [Function.iterate_succ_apply']
    exact ht _
  refine ⟨X,rfl,fun i => ⟨hX i,?_⟩⟩
  induction i with
  | zero =>
    rw [pow_zero]
    change JetBound ((X 1).u - 0) 1 ∧ JetBound ((X 1).v - 0) 1
    rw [sub_zero,sub_zero]
    exact ⟨(X 1).bu,(X 1).bv⟩
  | succ i ih =>
    rw [pow_succ,mul_one_div]
    exact h.contract (hX (i+1)) (hX i) (by positivity) ih

theorem jet_limit {u : ℕ → ℂ → F} (hs : ∀ i, ContDiff ℝ ∞ (u i))
    (hb : ∀ i, JetBound (u i) 1)
    (hd : ∀ i, JetBound (u (i+1)-u i) ((1/2:ℝ)^i)) :
    ∃ a : ℂ → F, ContDiff ℝ 1 a ∧ JetBound a 1 ∧
      TendstoUniformly (fun i => jet (u i)) (jet a) atTop := by
  have h (z : ℂ) (n : ℕ) : dist (jet (u n) z) (jet (u (n+1)) z) ≤ 1*(1/2:ℝ)^n := by
    have h' := (hd n).1 z
    rw [jet_sub (hs _) (hs _),Pi.sub_apply] at h'
    rwa [dist_comm,dist_eq_norm,one_mul]
  have hr : (1/2:ℝ) < 1 := by norm_num
  choose J hJ using fun z => cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ hr (h z))
  have hu : TendstoUniformly (fun i => jet (u i)) J atTop := by
    have ht : Tendsto (fun n : ℕ => 1 * (1/2:ℝ)^n / (1-1/2)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) hr).div_const
        (1-1/2 : ℝ))
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn z
    rw [dist_comm]
    exact (dist_le_of_le_geometric_of_tendsto _ _ hr (h z) (hJ z) n).trans_lt hn
  let a := fun z => (J z).1
  let b := fun z => (J z).2
  have hv : TendstoUniformly (fun n => fderiv ℝ (u n)) b atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with n hn z
    exact lt_of_le_of_lt (le_max_right _ _) (show _ < ε from hn z)
  have ha : ∀ z, HasFDerivAt a (b z) z :=
    hasFDerivAt_of_tendstoUniformly hv
      (fun n z => ((hs n).differentiable (by decide) z).hasFDerivAt) (fun z => (hJ z).fst_nhds)
  have he : fderiv ℝ a = b := funext fun z => (ha z).fderiv
  have hj : jet a = J := by unfold jet; rw [he]
  refine ⟨a,contDiff_one_iff_fderiv.mpr ⟨fun z => (ha z).differentiableAt,?_⟩,?_,by rwa [hj]⟩
  · rw [he]
    exact hv.continuous (Eventually.of_forall fun i => (hs i).continuous_fderiv (by decide)).frequently
  constructor
  · rw [hj]
    exact fun z => le_of_tendsto (hJ z).norm (Eventually.of_forall fun i => (hb i).1 z)
  rw [hj]
  intro x y
  exact le_of_tendsto ((hJ y).sub (hJ x)).norm (Eventually.of_forall fun i => (hb i).2 x y)

end AncientKRF.Sphere.Dolbeault
end

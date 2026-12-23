import KRFSphere.GraphLimit

/-! # Solving the nonlinear equation and retaining smooth approximations -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F}

variable {g : ℂ → F} {A B : ℂ × Jet F → F} {r : ℝ}

def ContinuousRhs (A : ℂ × Jet F → F) : Prop :=
  ∀ z j, ‖j‖ ≤ 1 → ContinuousAt A (z,j)

theorem limit_rhs (hc : ContinuousRhs A)
    {u : ℕ → ℂ → F} (hb : JetBound f 1)
    (hu : TendstoUniformly (fun i => jet (u i)) (jet f) atTop)
    (hd : ∀ i, dbar (u (i+1)) = rhs A (u i)) : dbar f = rhs A f := by
  funext z
  have hj := hu.tendsto_at z
  have h₁ : Tendsto (fun n => rhs A (u n) z) atTop (𝓝 (rhs A f z)) :=
    (hc z _ (hb.1 z)).tendsto.comp (tendsto_const_nhds.prodMk_nhds hj)
  have hv : Tendsto (fun n => fderiv ℝ (u n) z) atTop (𝓝 (fderiv ℝ f z)) :=
    hj.snd_nhds
  have ht : Continuous (fun L : ℂ →L[ℝ] F => (1/2:ℝ) • (L 1 + Complex.I • L Complex.I)) := by
    fun_prop
  have h₂ : Tendsto (fun n => dbar (u n) z) atTop (𝓝 (dbar f z)) :=
    (ht.tendsto _).comp hv
  exact tendsto_nhds_unique_of_eventuallyEq (h₂.comp (tendsto_add_atTop_nat 1)) h₁
    (Eventually.of_forall fun i => congrFun (hd i) z)

variable [CompleteSpace F]

/-- Both charts solve the equation through their origins. Smooth graphs
converge with their derivatives, even if regularity of the limit has
only been established up to the first derivative. -/
theorem Compatible.solution (h : Compatible A B) (ha : ContinuousRhs A) (hb : ContinuousRhs B) :
    ∃ f g : ℂ → F, ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ Matches (fun _ => 1) f g ∧
      f 0 = 0 ∧ JetBound f 1 ∧ JetBound g 1 ∧ dbar f = rhs A f ∧ dbar g = rhs B g ∧
      ∃ X : ℕ → Graph F, TendstoUniformly (fun i => jet (X i).u) (jet f) atTop ∧
        TendstoUniformly (fun i => jet (X i).v) (jet g) atTop := by
  obtain ⟨X,_,hx⟩ := h.iterates
  obtain ⟨u,hu,bu,h₁⟩ := jet_limit (fun i => (X i).hu) (fun i => (X i).bu)
    (fun i => (hx i).2.1)
  obtain ⟨v,hv,bv,h₂⟩ := jet_limit (fun i => (X i).hv) (fun i => (X i).bv)
    (fun i => (hx i).2.2)
  refine ⟨u,v,hu,hv,?_,?_,bu,bv,limit_rhs ha bu h₁ (fun i => (hx i).1.1),
    limit_rhs hb bv h₂ (fun i => (hx i).1.2),X,h₁,h₂⟩
  · intro z hz
    rw [one_smul]
    exact tendsto_nhds_unique_of_eventuallyEq (h₂.tendsto_at z).fst_nhds
      (h₁.tendsto_at (invChart z)).fst_nhds
      (Eventually.of_forall fun i => ((X i).hm z hz).trans (one_smul ℂ _))
  exact tendsto_nhds_unique_of_eventuallyEq (h₁.tendsto_at 0).fst_nhds
    tendsto_const_nhds (Eventually.of_forall fun i => (X i).base)

end AncientKRF.Sphere.Dolbeault
end

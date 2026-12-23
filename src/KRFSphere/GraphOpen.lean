import KRFSphere.GraphSphere

/-! # Passing strict inequalities to smooth graph approximations -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F}

open Complex
variable {p : ℂ →L[ℝ] F} {K : Operator F} {J : StructureMap F}

variable {A : ℂ × Jet F → ℝ}

def PositiveTest (J : StructureMap F) (A : ℂ × Jet F → ℝ) : Prop :=
  ∀ z (j : Jet F), ‖z‖ ≤ 4 → ‖j‖ ≤ 1 →
    (∀ a, residual (J (z,j.1)) j.2 a = 0) →
    0 < (J (z,j.1) (1,j.2 1)).1.im →
    ContinuousAt A (z,j) ∧ 0 < A (z,j)

theorem ComplexGraph.open_test {u : ℕ → ℂ → F} (h : ComplexGraph J f)
    (hf : ContDiff ℝ 1 f) (hb : JetBound f 1)
    (hu : TendstoUniformly (fun i => jet (u i)) (jet f) atTop) (ha : PositiveTest J A) :
    ∀ᶠ i in atTop, ∀ z, ‖z‖ ≤ 4 → 0 < A (input (u i) z) := by
  let K := closedBall (0:ℂ) 4
  have hk : IsCompact K := isCompact_closedBall _ _
  have hj : Continuous (jet f) :=
    hf.continuous.prodMk (contDiff_one_iff_fderiv.mp hf).2
  have hh : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝ˢ K, 0 < A (input (u p.1) p.2) := by
    rw [hk.prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]
    intro z hz
    have hz' : ‖z‖ ≤ 4 := mem_closedBall_zero_iff.mp hz
    obtain ⟨hc,hp⟩ := ha z _ hz' (hb.1 z) (h z hz').1 (h z hz').2
    let l := (atTop : Filter ℕ) ×ˢ 𝓝 z
    have ht : TendstoUniformly (fun p : ℕ × ℂ => jet (u p.1)) (jet f) l := by
      apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      exact tendsto_fst.eventually (Metric.tendstoUniformly_iff.mp hu ε hε)
    have hd : Tendsto (fun p : ℕ × ℂ => input (u p.1) p.2) l (𝓝 (z,jet f z)) :=
      tendsto_snd.prodMk_nhds (ht.tendsto_comp hj.continuousAt tendsto_snd)
    exact (hc.tendsto.comp hd).eventually (lt_mem_nhds hp)
  exact hh.curry.mono fun _ hi _ hz => hi.self_of_nhdsSet _ (mem_closedBall_zero_iff.mpr hz)

variable [CompleteSpace F] {J' : StructureMap F} {B : ℂ × Jet F → ℝ}

theorem smooth_positive_graph (hn : Patch J) (hs : Patch J') (ho : Overlap J J')
    (ha : PositiveTest J A) (hb : PositiveTest J' B) :
    ∃ X : Graph F, (∀ z, ‖z‖ ≤ 4 → 0 < A (input X.u z)) ∧
      (∀ z, ‖z‖ ≤ 4 → 0 < B (input X.v z)) := by
  obtain ⟨_,_,hu,hv,_,_,bu,bv,cu,cv,X,tu,tv⟩ := graph_sphere hn hs ho
  obtain ⟨i,hi⟩ := ((cu.open_test hu bu tu ha).and (cv.open_test hv bv tv hb)).exists
  exact ⟨X i,hi⟩

end AncientKRF.Sphere.Dolbeault
end

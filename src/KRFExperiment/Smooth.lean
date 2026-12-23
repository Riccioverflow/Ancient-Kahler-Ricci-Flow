import KRFExperiment.Rescale

/-! # Smoothness of the metric under parabolic rescaling -/
noncomputable section
open Bundle Manifold FiberBundle Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Metric.SolutionBasic

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem JointSmooth.restrict {S : SolutionFamily (I := I) (M := M)} {U V : Set ℝ}
    (h : JointSmooth S U) (sub : V ⊆ U) : JointSmooth S V :=
  ContMDiffOn.mono h (fun _ hp => ⟨sub hp.1, hp.2⟩)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
theorem scale_fibers {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {V : M → Type*} [TopologicalSpace (TotalSpace B V)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle B V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ B V]
    (Q : ℝ) {f : (q : ℝ × M) → V q.2} {W : Set (ℝ × M)}
    (h : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, B)) ∞
      (fun q : ℝ × M => (⟨q.2, f q⟩ : TotalSpace B V)) W) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, B)) ∞
      (fun q : ℝ × M => (⟨q.2, Q • f q⟩ : TotalSpace B V)) W := by
  intro p hp
  have hp' := h p hp
  rw [Bundle.contMDiffWithinAt_totalSpace_iff] at hp' ⊢
  refine ⟨hp'.1, ?_⟩
  let e := trivializationAt B V p.2
  have hbase : e.baseSet ∈ 𝓝 p.2 :=
    e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt B V p.2)
  have hc : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun _ : ℝ × M => Q)
      W p := contMDiffWithinAt_const
  refine (hc.smul hp'.2).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds (x := p) hbase)] with q hq'
    exact (e.linear ℝ hq').2 Q (f q)
  · exact (e.linear ℝ (mem_baseSet_trivializationAt B V p.2)).2 Q (f p)

variable [T2Space M] [SigmaCompactSpace M]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 700000 in
theorem AncientFlow.zoom_smooth (F : AncientFlow I M) (t : ℝ) {Q : ℝ} (hq : 0 < Q)
    (U : Set ℝ) (hU : ∀ s ∈ U, t + s/Q ≤ 0) :
    JointSmooth (F.zoom t hq) U := by
  let φ : ℝ × M → ℝ × M := fun p => (t + p.1/Q, p.2)
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ φ := by
    have ht : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r : ℝ => t + r/Q) := by
      rw [contMDiff_iff_contDiff]
      exact contDiff_const.add (contDiff_id.div_const Q)
    exact (ht.comp contMDiff_fst).prodMk contMDiff_snd
  have hmap : (U ×ˢ (Set.univ : Set M)) ⊆ φ ⁻¹' (Set.Iic 0 ×ˢ Set.univ) :=
    fun _ hp => ⟨hU _ hp.1, Set.mem_univ _⟩
  have h := ContMDiffOn.comp F.smooth hφ.contMDiffOn hmap
  let _ : ∀ x : M, ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) := fun _ => inferInstance
  exact scale_fibers (B := E →L[ℝ] E →L[ℝ] ℝ)
    (V := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    Q (f := fun q => (F.S.metric (t + q.1/Q)).inner q.2) h

end AncientKRF
end

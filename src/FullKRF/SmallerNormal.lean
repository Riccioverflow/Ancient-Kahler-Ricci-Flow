import KRFRank.NormalCharts

/-! # Normal charts with any sufficiently small positive radius on a compact space -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff NNReal ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Paper.Cross
open AncientKRF.Symmetry
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,E) M)]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {hn : IsMetricNorm (I := 𝓘(ℝ,E)) g}
  {ρ : ℝ} {p q : M} {e e' : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E M ∞}
local notation "I₁" => 𝓘(ℝ,E)


theorem smaller [CompactSpace M] (hn : IsMetricNorm (I := 𝓘(ℝ,E)) g) :
    ∀ᶠ ρ : ℝ in 𝓝 0, 0 < ρ → ∀ p, ∃ e, Normal hn ρ p e := by
  have hu : ∀ᶠ ρ : ℝ in 𝓝 0, ∀ p ∈ (univ : Set M),
      0 < ρ → ∃ e, Normal hn ρ p e := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    obtain ⟨W,hW,δ,hδ,h⟩ :=
      g.exists_nhds_expMap_partialHomeomorph (r := ⊤) (by norm_num) x
    filter_upwards [(continuous_fst.tendsto ((0:ℝ),x)).eventually (ge_mem_nhds hδ),
      (continuous_snd.tendsto ((0:ℝ),x)).eventually hW] with z h₁ h₂ hr
    rcases z with ⟨ρ,p⟩
    change 0 < ρ at hr
    obtain ⟨a,ha,hx,hd,hi⟩ := h p h₂ ρ hr.le h₁
    obtain ⟨ht,_⟩ := g.expChart_target_eq_ball_and_dist_eq (r := ⊤)
      (by norm_num) hn hr a ha hx hi
    let e : PartialDiffeomorph I₁ I₁ E M ∞ :=
      { toPartialEquiv := a.toPartialEquiv
        open_source := a.open_source
        open_target := a.open_target
        contMDiffOn_toFun := hd
        contMDiffOn_invFun := hi }
    have hz : (0:E) ∈ a.source := by
      rw [ha,mem_ofPred]
      change g.inner p (0 : TangentSpace I₁ p) 0 < ρ^2
      simpa using pow_pos hr 2
    have he (v : E) (hv : v ∈ a.source) : a v = expMapIntrinsic g hn p v :=
      (hx v hv).2.trans (g.expMapIntrinsic_eq_expMap hn p v).symm
    have hc : a 0 = p := by
      rw [(hx 0 hz).2]
      exact (g.expMap_eq_smooth_expMap p 0 (hx 0 hz).1).trans (expMap_zero g p)
    refine ⟨e,ha,ht,he,hz,hc,?_⟩
    have ev : (a : E → M) =ᶠ[𝓝 0] (fun v : E => expMapIntrinsic g hn p v) :=
      eventually_of_mem (a.open_source.mem_nhds hz) he
    have hu := ev.mfderiv_eq (I := I₁) (I' := I₁)
    rw [Smoothness.AtZero.mfderiv_expMapIntrinsic_at_zero g hn p] at hu
    exact hu
  exact hu.mono fun _ h hr p => h p (mem_univ _) hr

end AncientKRF.Paper.Cross
end

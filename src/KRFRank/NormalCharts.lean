import KRFRank.Cartan
import DifferentialGeometry.Geometry.Exponential.FiniteMetric.UniformNormalCharts
import DifferentialGeometry.Geometry.Exponential.FiniteMetric.SmoothAgreement
import DifferentialGeometry.Geometry.Exponential.Smoothness.AtZero.IntrinsicDerivative

/-! # A single radius of smooth normal coordinates for the compact slice -/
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

namespace AncientKRF.Symmetry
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


structure Normal (hn : IsMetricNorm (I := 𝓘(ℝ,E)) g) (ρ : ℝ) (p : M)
    (e : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E M ∞) : Prop where
  source : e.source = {v : E | g.inner p v v < ρ^2}
  target : e.target = Metric.ball p ρ
  exp : ∀ v ∈ e.source, e v = expMapIntrinsic g hn p v
  origin : (0:E) ∈ e.source
  center : e 0 = p
  deriv : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e 0 = ContinuousLinearMap.id ℝ E

theorem normals [CompactSpace M] (hn : IsMetricNorm (I := 𝓘(ℝ,E)) g) :
    ∃ ρ > (0:ℝ), ∀ p, ∃ e, Normal hn ρ p e := by
  obtain ⟨ρ,hr,hρ⟩ := g.exists_uniform_normal_charts (r := ⊤) le_top hn isCompact_univ
  refine ⟨ρ,hr,fun p => ?_⟩
  obtain ⟨a,ha,ht,hx,hd,hi,_⟩ := hρ p (mem_univ _)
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

end AncientKRF.Symmetry
end

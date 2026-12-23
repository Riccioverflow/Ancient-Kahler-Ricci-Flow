import KRFRank.SlideIsometry
import KRFRank.GlobalLaw
import KRFRank.Track

/-! # Local linear forms of the projections of the global product -/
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

namespace AncientKRF.TwoPlanes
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

variable (D : TangentReflection g) {c : ℝ}

local notation "I₂" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E)
namespace TangentReflection
omit [T2Space (TangentBundle 𝓘(ℝ,E) M)]

open Rectangles
variable {r : ℝ} {m : M → M → M}

def ProjectionChart (c : ℝ) (m : M → M → M) (p : M) : Prop :=
  ∃ e : PartialDiffeomorph I₁ I₁ E M ∞, 0 ∈ e.source ∧ e 0 = p ∧
    mfderiv I₁ I₁ e 0 = ContinuousLinearMap.id ℝ E ∧
    ∀ᶠ v in 𝓝 (0:E), m (e v) p = e (D.project c p v)

structure GlobalProduct (D : TangentReflection g) (c : ℝ) (m : M → M → M) : Prop where
  law : RectangleLaw m
  iso : Rigid (g.prod g) (Rectangles.exchange m)
  left : ∀ z, D.Cross c z (fun z => m z.1 z.2)
  right : ∀ z, D.Cross (-c) z (fun z => m z.2 z.1)
  first : ∀ p, D.ProjectionChart c m p
  second : ∀ p, D.ProjectionChart (-c) (Function.swap m) p

omit [CompleteSpace E] in
theorem chart_of_mix (he : Normal hn ρ p e)
    (hh : (fun z : M × M => m z.1 z.2) =ᶠ[𝓝 (p,p)]
      (fun z => D.mix hn p e c z.1 z.2)) : D.ProjectionChart c m p := by
  refine ⟨e,he.origin,he.center,he.deriv,?_⟩
  have ht : Tendsto e (𝓝 0) (𝓝 p) := he.center ▸ (e.mdifferentiableAt (by simp) he.origin).continuousAt
  have hv : Tendsto (D.project c p) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (D.project c p).continuous.tendsto 0
  have hu : e.symm p = 0 := (congrArg e.symm he.center.symm).trans (e.left_inv he.origin)
  filter_upwards [e.open_source.mem_nhds he.origin,hv (e.open_source.mem_nhds he.origin),
    hh.comp_tendsto (ht.prodMk_nhds (tendsto_const_nhds (x := p)))] with v h₁ h₂ h₃
  refine h₃.trans ?_
  change D.mix hn p e c (e v) p = e (D.project c p v)
  have hl : e.symm (e v) = v := e.left_inv h₁
  have hz : D.project c p (e.symm (e v)) + D.project (-c) p (e.symm p) = D.project c p v := by
    rw [hl,hu,map_zero,add_zero]
  exact (congrArg (fun w : E => expMapIntrinsic g hn p w) hz).trans (he.exp _ h₂).symm

theorem projection_charts {A : M → PartialDiffeomorph I₁ I₁ E M ∞}
    (h : D.Parallel) (hr : 0 < ρ) (ha : ∀ p, MixChart hn ρ p (A p))
    (hc : c*c = 1)
    (he : Rectangles.exchange (D.localMix hn A c) =ᶠ[𝓝 (p,p)] Rectangles.exchange m) :
    D.ProjectionChart c m p ∧ D.ProjectionChart (-c) (Function.swap m) p := by
  constructor
  · apply D.chart_of_mix (ha p).toNormal
    filter_upwards [he,Metric.ball_mem_nhds (p,p) (show 0 < ρ/4 by positivity)] with z hz hd
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hd
    exact (congrArg Prod.fst hz).symm.trans (D.localMix_eq h ha hc hd.1 hd.2)
  apply D.chart_of_mix (ha p).toNormal
  filter_upwards [he,Metric.ball_mem_nhds (p,p) (show 0 < ρ/4 by positivity)] with z hz hd
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hd
  exact (congrArg Prod.snd hz).symm.trans ((D.localMix_eq h ha hc hd.2 hd.1).trans (D.mix_swap _ _ _))

end TangentReflection
end AncientKRF.TwoPlanes
end

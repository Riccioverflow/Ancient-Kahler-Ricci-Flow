import KRFRank.NormalCharts

/-! # Transferring the metric between two normal charts -/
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

variable {L : E ≃L[ℝ] E}


structure Matches (g : SmoothRiemannianMetric 𝓘(ℝ,E) M) (p q : M) (L : E ≃L[ℝ] E) : Prop where
  inner : ∀ v w : E, g.inner q (L v) (L w) = g.inner p v w
  curve : ∀ v w u : E, radial g q (L v) (L w) (L u) = radial g p v w u

omit [CompleteSpace E] [T2Space (TangentBundle 𝓘(ℝ,E) M)] in
theorem Normal.map (he : Normal hn ρ p e) (hf : Normal hn ρ q e') (h : Matches g p q L)
    {u : E} (hu : u ∈ e.source) : L u ∈ e'.source := by
  rw [he.source,mem_ofPred] at hu
  rw [hf.source,mem_ofPred,h.inner]
  exact hu

omit [CompleteSpace E] [T2Space (TangentBundle 𝓘(ℝ,E) M)] in
theorem Normal.norm (he : Normal hn ρ p e) {u : E} (hu : u ∈ e.source) (v : E) :
    g.inner (e u) (mfderiv I₁ I₁ e u v) (mfderiv I₁ I₁ e u v) =
    g.inner (expMapIntrinsic g hn p u)
      (mfderiv I₁ I₁ (fun x : E => expMapIntrinsic g hn p x) u v)
      (mfderiv I₁ I₁ (fun x : E => expMapIntrinsic g hn p x) u v) := by
  have hh : (e : E → M) =ᶠ[𝓝 u] (fun x : E => expMapIntrinsic g hn p x) :=
    eventually_of_mem (e.open_source.mem_nhds hu) he.exp
  have hd : (mfderiv I₁ I₁ e u : E →L[ℝ] E) =
      mfderiv I₁ I₁ (fun x : E => expMapIntrinsic g hn p x) u := hh.mfderiv_eq
  let a (z : M) (w : E) := g.inner z w w
  exact congrArg₂ a (he.exp _ hu) (DFunLike.congr_fun hd v)

omit [CompleteSpace E] [T2Space (TangentBundle 𝓘(ℝ,E) M)] in
theorem Normal.inner (he : Normal hn ρ p e) (hf : Normal hn ρ q e')
    (hp : ParallelRadial g) (h : Matches g p q L) {u : E} (hu : u ∈ e.source) (v w : E) :
    g.inner (e' (L u)) (mfderiv I₁ I₁ e' (L u) (L v)) (mfderiv I₁ I₁ e' (L u) (L w)) =
      g.inner (e u) (mfderiv I₁ I₁ e u v) (mfderiv I₁ I₁ e u w) := by
  have hs (a : E) :
      g.inner (e' (L u)) (mfderiv I₁ I₁ e' (L u) (L a)) (mfderiv I₁ I₁ e' (L u) (L a)) =
      g.inner (e u) (mfderiv I₁ I₁ e u a) (mfderiv I₁ I₁ e u a) := by
    rw [he.norm hu,hf.norm (he.map hf h hu)]
    exact exp_inner_self g hn g hn p q u a L h.inner hp hp (fun b c => h.curve b c u)
  have hs' := hs (v+w)
  simp only [map_add,add_apply] at hs'
  rw [g.symm (e' (L u)) (mfderiv I₁ I₁ e' (L u) (L w)) (mfderiv I₁ I₁ e' (L u) (L v)),
      g.symm (e u) (mfderiv I₁ I₁ e u w) (mfderiv I₁ I₁ e u v)] at hs'
  linarith only [hs',hs v,hs w]

end AncientKRF.Symmetry
end

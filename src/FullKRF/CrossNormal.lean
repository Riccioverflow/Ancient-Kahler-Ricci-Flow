import KRFRank.NormalTransfer

/-! # Cartan comparison on two compact spaces with parallel curvature -/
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
  {N : Type*} [MetricSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ,E) ∞ N] [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ,E) N)]
  [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) N] [CompleteSpace N]
  [IsContinuousRiemannianBundle E (fun x : N => TangentSpace 𝓘(ℝ,E) x)]
  {k : SmoothRiemannianMetric 𝓘(ℝ,E) N} {hk : IsMetricNorm (I := 𝓘(ℝ,E)) k}
  {ρ : ℝ} {p : M} {q : N} {e : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E M ∞}
  {e' : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E N ∞}
local notation "I₁" => 𝓘(ℝ,E)

variable {L : E ≃L[ℝ] E}


structure Matches (g : SmoothRiemannianMetric 𝓘(ℝ,E) M) (k : SmoothRiemannianMetric 𝓘(ℝ,E) N) (p : M) (q : N) (L : E ≃L[ℝ] E) : Prop where
  inner : ∀ v w : E, k.inner q (L v) (L w) = g.inner p v w
  curve : ∀ v w u : E, radial k q (L v) (L w) (L u) = radial g p v w u

omit [CompleteSpace E] [T2Space (TangentBundle 𝓘(ℝ,E) M)] [T2Space (TangentBundle 𝓘(ℝ,E) N)] in
theorem normal_map (he : Normal hn ρ p e) (hf : Normal hk ρ q e') (h : Matches g k p q L)
    {u : E} (hu : u ∈ e.source) : L u ∈ e'.source := by
  rw [he.source,mem_ofPred] at hu
  rw [hf.source,mem_ofPred,h.inner]
  exact hu

omit [CompleteSpace E] [T2Space (TangentBundle 𝓘(ℝ,E) M)] [T2Space (TangentBundle 𝓘(ℝ,E) N)] in
theorem normal_inner (he : Normal hn ρ p e) (hf : Normal hk ρ q e')
    (hp : ParallelRadial g) (hq : ParallelRadial k) (h : Matches g k p q L) {u : E} (hu : u ∈ e.source) (v w : E) :
    k.inner (e' (L u)) (mfderiv I₁ I₁ e' (L u) (L v)) (mfderiv I₁ I₁ e' (L u) (L w)) =
      g.inner (e u) (mfderiv I₁ I₁ e u v) (mfderiv I₁ I₁ e u w) := by
  have hs (a : E) :
      k.inner (e' (L u)) (mfderiv I₁ I₁ e' (L u) (L a)) (mfderiv I₁ I₁ e' (L u) (L a)) =
      g.inner (e u) (mfderiv I₁ I₁ e u a) (mfderiv I₁ I₁ e u a) := by
    rw [he.norm hu,hf.norm (normal_map he hf h hu)]
    exact exp_inner_self g hn k hk p q u a L h.inner hp hq (fun b c => h.curve b c u)
  have hs' := hs (v+w)
  simp only [map_add,add_apply] at hs'
  rw [k.symm (e' (L u)) (mfderiv I₁ I₁ e' (L u) (L w)) (mfderiv I₁ I₁ e' (L u) (L v)),
      g.symm (e u) (mfderiv I₁ I₁ e u w) (mfderiv I₁ I₁ e u v)] at hs'
  linarith only [hs',hs v,hs w]

end AncientKRF.Paper.Cross
end

import KRFRank.PlaneMix
import KRFRank.NormalDistance

/-! # The rectangle identity on a uniform family of normal balls -/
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

structure MixChart (hn : IsMetricNorm (I := 𝓘(ℝ,E)) g) (ρ : ℝ) (p : M)
    (e : PartialDiffeomorph I₁ I₁ E M ∞) : Prop extends Normal hn ρ p e where
  distance : ∀ x ∈ e.target, g.inner p (e.symm x) (e.symm x) = (dist x p)^2

theorem mix_charts [CompactSpace M] (hn : IsMetricNorm (I := 𝓘(ℝ,E)) g) :
    ∃ ρ > (0:ℝ), ∀ p, ∃ e, MixChart hn ρ p e := by
  obtain ⟨r,hr,hc⟩ := normals_dist hn
  refine ⟨r,hr,fun x => ?_⟩
  obtain ⟨f,hf,hd⟩ := hc x
  exact ⟨f,hf,hd⟩

omit [T2Space (TangentBundle 𝓘(ℝ,E) M)]

omit [CompleteSpace E] in
theorem MixChart.log_small (he : MixChart hn ρ p e) {x y : M}
    (hx : dist x p < ρ / 2) (hy : dist y p < ρ / 2) :
    g.inner p (e.symm x) (e.symm x) + g.inner p (e.symm y) (e.symm y) < ρ^2 := by
  have hρ : 0 < ρ := by linarith [dist_nonneg (x := x) (y := p)]
  rw [he.distance x (by rw [he.target,Metric.mem_ball]; linarith),
    he.distance y (by rw [he.target,Metric.mem_ball]; linarith)]
  nlinarith only [sq_lt_sq' (by linarith [dist_nonneg (x := x) (y := p)] : -(ρ/2) < dist x p) hx,
    sq_lt_sq' (by linarith [dist_nonneg (x := y) (y := p)] : -(ρ/2) < dist y p) hy,sq_nonneg ρ]

omit [CompleteSpace E] in
theorem TangentReflection.rectangle (hd : D.Orthogonal)
    (he : MixChart hn ρ p e) (hc : c*c = 1) {x y z w : M}
    (hx : dist x p < ρ / 2) (hy : dist y p < ρ / 2)
    (hz : dist z p < ρ / 2) (hw : dist w p < ρ / 2) :
    D.mix hn p e c (D.mix hn p e c x y) (D.mix hn p e c z w) = D.mix hn p e c x w := by
  have hxy := (D.mix_log he.toNormal hc (he.log_small hx hy) hd).2
  have hzw := (D.mix_log he.toNormal hc (he.log_small hz hw) hd).2
  have hc' : -c * -c = 1 := by rw [neg_mul_neg,hc]
  have hz' : D.project (-c) p (D.project c p (e.symm z)) = 0 := by
    simpa only [neg_neg] using D.project_zero hd hc' p (e.symm z)
  conv_lhs => rw [mix]
  rw [hxy,hzw,map_add,map_add,D.project_project hd hc,D.project_project hd hc',
    D.project_zero hd hc,hz',add_zero,zero_add]
  rfl

end AncientKRF.TwoPlanes
end

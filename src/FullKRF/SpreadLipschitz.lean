import FullKRF.SpreadGradient
import DifferentialGeometry.Geometry.Comparison.MeanValue

/-! # Spatial Lipschitz control at each past time -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M}

namespace ScalarSpread
open RealPropagation
open Propagation
open Harnack hiding clock penalty
open Harnack.Height Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 1100000
variable [SigmaCompactSpace M] {F : AncientFlow I M} {K a b L B T : ℝ}

variable {q w P Z A c : ℝ} {N : ℕ}

open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison
open scoped ENNReal

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [ConnectedSpace M]

omit [CompleteSpace E] [BoundarylessManifold I M] in
private theorem metric_lipschitz (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ,ℝ) ∞ u) (hl : 0 < L)
    (h : ∀ x (v : TangentSpace I x),
      |g.inner x (gradientFun g u x) v| ≤ L * Real.sqrt (g.inner x v v)) (o y : M) :
    |u y - u o| ≤ L*(riemannianEDistOf g o y).toReal := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have hm (x z : M) : riemannianEDistOf g x z = ENNReal.ofReal (dist x z) := edist_dist x z
  rw [hm,ENNReal.toReal_ofReal dist_nonneg]
  refine abs_sub_le_of_mvfderiv_le_ball (I := I) (f := u) (p := o) g hm (r := dist y o + 1)
    hl (fun z _ => hu.mdifferentiable (by simp) z) ?_ (show y ∈ Metric.ball o (dist y o+1)
      from Metric.mem_ball.mpr (by linarith))
  intro z _ v
  rw [← inner_gradientFun g]
  exact h z v

omit [BoundarylessManifold I M] in
theorem lipschitz (hi : F.IsTypeI) :
    ∃ L > (0:ℝ), ∀ t < 0, ∀ o y : M,
      |F.S.scalar t y - F.S.scalar t o| ≤ L/(clock t)^3 * radius F.S o t y := by
  obtain ⟨L,hL,hg⟩ := gradient hi
  refine ⟨L,hL,fun t ht o y => ?_⟩
  have hp := clock_pos ht.le
  have hs : ContMDiff I 𝓘(ℝ,ℝ) ∞ (F.S.scalar t) := by
    have hd := scalar_joint F.S F.onPast
    have ed : ContMDiff I (𝓘(ℝ,ℝ).prod I) ∞ (fun y : M => (t,y)) :=
      (contMDiff_const (c := t)).prodMk contMDiff_id
    have H₁ := hd.comp_contMDiff ed (fun _ => ⟨ht,mem_univ _⟩)
    exact H₁
  exact metric_lipschitz (F.S.metric t) hs (by positivity : 0 < L/(clock t)^3)
    (hg t ht) o y

end ScalarSpread
end AncientKRF
end

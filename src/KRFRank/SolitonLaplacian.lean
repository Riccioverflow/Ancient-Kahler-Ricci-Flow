import KRFRank.SolitonPair

/-! # Two scalar equations and a contraction identity in complex dimension two -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Intrinsic
open DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp

namespace AncientKRF.Soliton
open EntropyRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {τ : ℝ}

attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
local notation "Smooth" => ContMDiff I 𝓘(ℝ,ℝ) ∞

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


variable {f : C^∞⟮I, M; ℝ⟯}
local notation "dimR" => (Module.finrank ℝ E : ℝ)

open TwoPlanes
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
variable {J : TangentJ I M}

omit [BoundarylessManifold I M] in
theorem potential_lap (hs : gradientRicciSoliton g f 1) (hd : Module.finrank ℝ E = 4)
    (x : M) : ΔG g f x = 2 - metricScalarAt g x := by
  have h := gradientRicciSoliton_trace hs x
  rw [hd] at h
  push_cast at h
  linarith

omit [BoundarylessManifold I M] in
theorem scalar_lap (hs : gradientRicciSoliton g f 1) (x : M) :
    ΔG g ⟨metricScalarAt g,metricScalar_smooth g⟩ x = hessianProduct g x -
      (1 - metricScalarAt g x) * (2 - metricScalarAt g x) + pairing g f (metricScalarAt g) x := by
  have he := gradientRicciSoliton_weightedLaplacian_scalar hs x
  rw [weightedLaplacian_apply] at he
  change ΔG g ⟨metricScalarAt g,metricScalar_smooth g⟩ x - pairing g f (metricScalarAt g) x =
    1 * metricScalarAt g x - 2 * normSq0S g x 2 (metricRicciAt g x) at he
  rw [hessianProduct,density]
  linarith only [he]

theorem scalar_gradient_square (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hk : IsKahler g J)
    (hd : Module.finrank ℝ E = 4) (x : M) (hb : BKAt g J x) :
    pairing g (metricScalarAt g) (metricScalarAt g) x =
      (1 - metricScalarAt g x) * (f x - metricScalarAt g x) +
      metricScalarAt g x * pairing g f (metricScalarAt g) x -
      hessianProduct g x / 2 * (f x - metricScalarAt g x) := by
  have h := scalar_gradient_pair hs hk hd x hb
  have hh := hn x
  change metricScalarAt g x + gradSq g f x = 1 * f x at hh
  change gradSq g (metricScalarAt g) x = _
  rw [show f x - metricScalarAt g x = gradSq g f x by linarith only [hh],hessianProduct]
  linarith only [h]

end AncientKRF.Soliton
end

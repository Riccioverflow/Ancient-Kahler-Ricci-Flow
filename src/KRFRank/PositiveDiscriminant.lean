import KRFRank.FormVanish

/-! # Hodge equality in positive orthogonal bisectional curvature -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology
local notation "TF" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)


open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
local notation "Fn" => C^∞⟮I,M;ℝ⟯

open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Elliptic

attribute [local instance] primitiveMeas primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
variable [CompactSpace M]


variable [ConnectedSpace M]

theorem potential_of_positive (hk : IsKahler g J) (hd : Module.finrank ℝ E = 4)
    (hp : ∀ y : M, ∀ a b, Adapted g J y ![a,J y a,b,J y b] →
      0 < bisec (paperRm g y) (J y) a b)
    (f : Fn) (hf : ∀ y, ΔG g f y = metricScalarAt g y - meanScalarCurvature g) :
    RicciPotential g J f (meanScalarCurvature g) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hc : RiemannianMetricComplete g := by
    constructor
    infer_instance
  let c := meanScalarCurvature g
  apply (primitive_zero_iff hk f c).mp
  exact (primitive_form_closed hk hc f c).vanish hk hc hd
    (primitive_symm hk f c) (fun y z => primitive_turn hk f c y z z)
    (fun y => primitive_trace hk f c y hd (hf y)) hp

theorem discriminant_of_positive (hk : IsKahler g J) (hd : Module.finrank ℝ E = 4)
    (hp : ∀ y : M, ∀ a b, Adapted g J y ![a,J y a,b,J y b] →
      0 < bisec (paperRm g y) (J y) a b) : ricciDiscriminant g = 0 := by
  obtain ⟨f,hf⟩ := scalar_poisson g hd
  exact (potential_of_positive hk hd hp f hf).discriminant hk hd

theorem discriminant_of_section (hk : IsKahler g J) (hd : Module.finrank ℝ E = 4)
    (hs : ∀ y : M, ∀ a b, g.inner y a a = 1 → g.inner y b b = 1 →
      g.inner y a b = 0 → 0 < paperRm g y a b a b) :
    ricciDiscriminant g = 0 := by
  apply discriminant_of_positive hk hd
  intro y a b he
  rw [(hk.identities y).b_sectional]
  have ha : g.inner y a a = 1 := by simpa using he.orth 0 0
  have hb : g.inner y b b = 1 := by simpa using he.orth 2 2
  exact add_pos (hs y a b ha hb (by simpa using he.orth 0 2))
    (hs y a (J y b) ha ((hk.orthogonal y b b).trans hb) (by simpa using he.orth 0 3))

end AncientKRF.TwoPlanes
end

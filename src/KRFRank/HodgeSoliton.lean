import KRFRank.HodgeIndex

/-! # Integral identities for compact Kähler Ricci soliton surfaces -/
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


omit [CompactSpace M] in
theorem soliton_potential (hk : IsKahler g J) {f : Fn} {σ : ℝ}
    (hs : gradientRicciSoliton g f σ) :
    RicciPotential g J ⟨-(f : M → ℝ),f.contMDiff.neg⟩ (2 * σ) := by
  intro x v w
  have h₁ := hs x v w
  have h₂ := hs x (J x v) (J x w)
  rw [hk.ricci_J,hk.orthogonal] at h₂
  have hn : hessFun g (-(f : M → ℝ)) = (-1:ℝ) • hessFun g f := by
    simpa only [neg_one_smul] using hessFun_smul g (-1) (f : M → ℝ)
  change 2 * ricciTensor g x v w = 2 * σ / 2 * g.inner x v w +
    hessFun g (-(f : M → ℝ)) x v w + hessFun g (-(f : M → ℝ)) x (J x v) (J x w)
  rw [hn,neg_one_smul]
  change 2 * ricciTensor g x v w = 2 * σ / 2 * g.inner x v w +
    -(hessFun g f x v w) + -(hessFun g f x (J x v) (J x w))
  linarith only [h₁,h₂]

theorem soliton_integrals [ConnectedSpace M] (hk : IsKahler g J)
    (hd : Module.finrank ℝ E = 4) {f : Fn} {σ : ℝ} (hs : gradientRicciSoliton g f σ) :
    ricciDiscriminant g = 0 ∧ meanScalarCurvature g = 2 * σ ∧
      densityIntegral g = 2 * σ^2 * surfaceArea g := by
  have hp := soliton_potential hk hs
  have hz := hp.discriminant hk hd
  refine ⟨hz,hp.mean hk hd,?_⟩
  rw [ricciDiscriminant,hp.total hk hd] at hz
  apply mul_left_cancel₀ (surfaceArea_pos g).ne'
  linarith only [hz]

end AncientKRF.TwoPlanes
end

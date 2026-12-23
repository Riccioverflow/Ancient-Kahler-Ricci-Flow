import KRFRank.PlaneField

/-! # Orthogonal tangent splitting and its behavior under Jacobi evolution

The splitting supplied by ordered planes in real dimension four and the
spectral splitting of a parallel tensor use the same global argument.
-/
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
open KahlerIdentities Sectional

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}


open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation


structure TangentReflection (g : SmoothRiemannianMetric I M) where
  reflect : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x

namespace TangentReflection

structure Orthogonal (D : TangentReflection g) : Prop where
  involutive : ∀ (x : M) (v : TangentSpace I x), D.reflect x (D.reflect x v) = v
  orthogonal : ∀ {x : M} {u v : TangentSpace I x} {c d : ℝ}, c*d = -1 →
    D.reflect x u = c • u → D.reflect x v = d • v → g.inner x u v = 0

structure Parallel (D : TangentReflection g) : Prop extends D.Orthogonal where
  pure_derivative : ∀ {c : ℝ} {γ : ℝ → M}, ContMDiff Iᵣ I ∞ γ →
    ∀ {Y : ∀ t, TangentSpace I (γ t)},
    DifferentiableAt ℝ (chartRepAt (I := I) γ Y 0) 0 →
    (∀ t, D.reflect (γ t) (Y t) = c • Y t) →
    D.reflect (γ 0) (covDerivAlong (I := I) g γ Y 0) =
      c • covDerivAlong (I := I) g γ Y 0
  jacobi : ∀ {γ : ℝ → M}, ContMDiff Iᵣ I ∞ γ →
    ∀ {Y Z : ∀ t, TangentSpace I (γ t)}, RadialField g γ Y → RadialField g γ Z →
    covDerivAlong (I := I) g γ Z 0 =
      D.reflect (γ 0) (covDerivAlong (I := I) g γ Y 0) →
    ∀ t ∈ Icc (0:ℝ) 1, Z t = D.reflect (γ t) (Y t)

end TangentReflection

def PlaneOrder.reflection (D : PlaneOrder g J) : TangentReflection g := ⟨D.reflect⟩

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] in
theorem PlaneOrder.reflection_orthogonal (D : PlaneOrder g J) (hd : Module.finrank ℝ E = 4) :
    D.reflection.Orthogonal := ⟨D.involutive hd,fun h h₁ h₂ => D.orthogonal hd h h₁ h₂⟩

theorem PlaneOrder.reflection_parallel (D : PlaneOrder g J) (h : ProductSlice g J) :
    D.reflection.Parallel := by
  refine ⟨D.reflection_orthogonal h.dim,?_,?_⟩
  · intro c γ hγ Y hy hp
    exact D.pure_derivative h hγ hy hp
  intro γ hγ Y Z hY hZ hd
  exact D.jacobi h hγ hY hZ hd

end AncientKRF.TwoPlanes
end

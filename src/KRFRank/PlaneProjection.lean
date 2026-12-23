import KRFRank.TangentReflection

/-! # The two complementary orthogonal projections -/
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
  {g : SmoothRiemannianMetric I M}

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

namespace TangentReflection
variable (D : TangentReflection g) {c : ℝ}

omit [CompleteSpace E] [FiniteDimensional ℝ E] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]

def linear (x : M) : E →L[ℝ] E := D.reflect x

theorem linear_apply (x : M) (v : E) : D.linear x v = D.reflect x v := rfl

def project (c : ℝ) (x : M) : E →L[ℝ] E :=
  (2:ℝ)⁻¹ • (ContinuousLinearMap.id ℝ E + c • D.linear x)

theorem project_apply (c : ℝ) (x : M) (u : E) :
    D.project c x u = (2:ℝ)⁻¹ • (u + c • D.linear x u) := rfl

theorem project_add (c : ℝ) (x : M) (u : E) :
    D.project c x u + D.project (-c) x u = u := by
  rw [project_apply,project_apply]
  module

theorem project_pure (hd : D.Orthogonal) (hc : c * c = 1) (x : M) (u : E) :
    (D.reflect x (D.project c x u) : E) = c • D.project c x u := by
  rw [project_apply,map_smul,map_add,map_smul,linear_apply,hd.involutive]
  rw [smul_comm c (2:ℝ)⁻¹,smul_add c,smul_smul c c,hc,one_smul,add_comm]

theorem project_eq (hc : c*c = 1) (hu : D.reflect x u = c • u) :
    D.project c x u = u := by
  rw [project_apply,linear_apply,hu,smul_smul,hc,one_smul]
  module

theorem project_project (hd : D.Orthogonal) (hc : c*c = 1) (x : M) (u : E) :
    D.project c x (D.project c x u) = D.project c x u :=
  D.project_eq hc (D.project_pure hd hc x u)

theorem project_zero (hd : D.Orthogonal) (hc : c*c = 1) (x : M) (u : E) :
    D.project c x (D.project (-c) x u) = 0 := by
  have hm := D.project_add c x (D.project (-c) x u)
  rwa [D.project_project hd (show -c * -c = 1 by rw [neg_mul_neg,hc]),add_eq_right] at hm

theorem project_orth (hd : D.Orthogonal) (hc : c*c = 1) (x : M) (u v : E) :
    g.inner x (D.project c x u) (D.project (-c) x v) = 0 :=
  hd.orthogonal (show c * -c = -1 by rw [mul_neg,hc]) (D.project_pure hd hc x u)
    (D.project_pure hd (show -c * -c = 1 by rw [neg_mul_neg,hc]) x v)

theorem project_norm (hd : D.Orthogonal) (hc : c*c = 1) (x : M) (u : E) :
    g.inner x (D.project c x u) (D.project c x u) +
      g.inner x (D.project (-c) x u) (D.project (-c) x u) = g.inner x u u := by
  have h₁ := D.project_orth hd hc x u u
  have h₂ := (g.symm x (D.project (-c) x u) (D.project c x u)).trans h₁
  conv_rhs => rw [← D.project_add c x u]
  simp only [map_add,add_apply,h₁,h₂,zero_add,add_zero]

theorem project_bound (hd : D.Orthogonal) (hc : c*c = 1) (x : M) (u : E) :
    g.inner x (D.project c x u) (D.project c x u) ≤ g.inner x u u := by
  apply le_trans _ (D.project_norm hd hc x u).le
  apply le_add_of_nonneg_right
  by_cases hz : D.project (-c) x u = 0
  · simp [hz]
  exact (g.pos _ _ hz).le

end TangentReflection
end AncientKRF.TwoPlanes
end

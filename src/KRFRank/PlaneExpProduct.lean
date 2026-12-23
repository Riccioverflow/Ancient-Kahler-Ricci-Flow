import KRFRank.PlaneProjection
import KRFRank.PlaneExpLength

/-! # The pulled-back metric is a product in exponential coordinates -/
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

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation
variable [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {hn : IsMetricNorm (I := I) g}

namespace TangentReflection
omit [CompleteSpace E] [BoundarylessManifold I M]
variable (D : TangentReflection g) {c : ℝ}

theorem exp_project (h : D.Parallel) (hn : IsMetricNorm (I := I) g)
    (c : ℝ) (p : M) (u a : E) :
    let F := fun z : E => expMapIntrinsic g hn p z
    mfderiv 𝓘(ℝ,E) I F u (D.project c p a) =
      D.project c (F u) (mfderiv 𝓘(ℝ,E) I F u a) := by
  let F := fun z : E => expMapIntrinsic g hn p z
  let L : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) I F u
  have hs : L (D.linear p a) = D.linear (F u) (L a) := D.exp_commutes h hn p u a
  change L (D.project c p a) = D.project c (F u) (L a)
  rw [project_apply,project_apply,map_smul,map_add,map_smul,hs]

theorem block_length (h : D.Parallel) (hn : IsMetricNorm (I := I) g)
    (hc : c*c = 1) (p : M) (u v a : E) :
    expInner g hn p (D.project c p u + D.project (-c) p v)
      (D.project c p a) (D.project c p a) =
      expInner g hn p u (D.project c p a) (D.project c p a) := by
  have eq (w : E) := D.exp_length h hn (D.project c p u)
    (show -c * c = -1 by rw [neg_mul,hc]) (D.project_pure h.toOrthogonal hc p a)
    (D.project_pure h.toOrthogonal (show -c * -c = 1 by rw [neg_mul_neg,hc]) p w)
  have he := eq u
  rw [D.project_add] at he
  exact (eq v).trans he.symm

theorem exp_split (h : D.Parallel) (hn : IsMetricNorm (I := I) g)
    (hc : c*c = 1) (p : M) (u a : E) :
    expInner g hn p u (D.project c p a) (D.project c p a) +
      expInner g hn p u (D.project (-c) p a) (D.project (-c) p a) =
      expInner g hn p u a a := by
  let F := fun z : E => expMapIntrinsic g hn p z
  let L := mfderiv 𝓘(ℝ,E) I F u
  have he (r : ℝ) : L (D.project r p a) = D.project r (F u) (L a) :=
    D.exp_project h hn r _ _ _
  change g.inner (F u) (L _) (L _) + g.inner (F u) (L _) (L _) = g.inner (F u) (L a) (L a)
  rw [he,he]
  exact D.project_norm h.toOrthogonal hc (F u) (L a)

/-- The formula is global on the tangent space. It needs no restriction
to an injectivity ball. -/
theorem exp_product (h : D.Parallel) (hn : IsMetricNorm (I := I) g)
    (hc : c*c = 1) (p : M) (u v a b : E) :
    expInner g hn p (D.project c p u + D.project (-c) p v)
      (D.project c p a + D.project (-c) p b) (D.project c p a + D.project (-c) p b) =
      expInner g hn p u (D.project c p a) (D.project c p a) +
      expInner g hn p v (D.project (-c) p b) (D.project (-c) p b) := by
  have hc' : -c * -c = 1 := by rw [neg_mul_neg,hc]
  have h₁ := D.block_length h hn hc' p v u b
  rw [neg_neg,add_comm] at h₁
  have hz : D.project (-c) p (D.project c p a) = 0 := by
    simpa only [neg_neg] using D.project_zero h.toOrthogonal hc' p a
  rw [← D.exp_split h hn hc p _ (D.project c p a + D.project (-c) p b)]
  simp only [map_add,D.project_project h.toOrthogonal hc,D.project_zero h.toOrthogonal hc,
    D.project_project h.toOrthogonal hc',hz,add_zero,zero_add]
  rw [D.block_length h hn hc,h₁]

end TangentReflection
end AncientKRF.TwoPlanes
end

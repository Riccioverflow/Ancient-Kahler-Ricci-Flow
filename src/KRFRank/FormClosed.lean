import KRFRank.PrimitiveField
import DifferentialGeometry.Geometry.Curvature.Bochner.ContractedBianchi

/-! # Differentiating the primitive representative on complex lines -/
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

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace



open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}

def FormClosed (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    (B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2) : Prop :=
  ∀ (x : M) (a z : TangentSpace I x),
    let D := metricNabla0S g B x
    (D (vec3 a z z) = D (vec3 z z a) + D (vec3 (J x z) (J x z) a)) ∧
    (D (vec3 a z z) = D (vec3 z a z) + D (vec3 (J x z) a (J x z)))

omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem dRic_symmetric (g : SmoothRiemannianMetric I M) (x : M)
    (a z w : TangentSpace I x) : dRic g x a z w = dRic g x a w z := by
  obtain ⟨b,hb⟩ := exists_orthonormal_basis g x
  rw [dRic_frame b hb,dRic_frame b hb]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dRm_pair,dRm_skew g x a w (b i),dRm_pair g x a (b i) w (b i),
    dRm_skew g x a (b i) z,neg_neg,dRm_pair]

omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem primitive_d1_symmetric (hk : IsKahler g J) (f : C^∞⟮I,M;ℝ⟯) (c : ℝ)
    (x : M) (a z w : TangentSpace I x) :
    let D := metricNabla0S g (primitiveField hk f c) x
    D (vec3 a z w) = D (vec3 a w z) := by
  dsimp only
  rw [primitive_d1,primitive_d1,dRic_symmetric,third_symm g f x a z w,
    third_symm g f x a (J x z) (J x w)]

omit [BoundarylessManifold I M] [CompleteSpace E] in
theorem dform_along (hγ : ContMDiff Iᵣ I ∞ γ)
    {A L Z : ∀ t, TangentSpace I (γ t)} (ha : Stationary g γ A 0)
    (hb : Stationary g γ L 0) (hz : Stationary g γ Z 0) :
    HasDerivAt (fun t => metricNabla0S g B (γ t) (vec3 (A t) (L t) (Z t)))
      (metricNabla0S g (metricNabla0S g B) (γ 0)
        (vec4 (mfderiv Iᵣ I γ 0 (1:ℝ)) (A 0) (L 0) (Z 0))) 0 := by
  let V : Fin 3 → ∀ t, TangentSpace I (γ t) := ![A,L,Z]
  have hp (i : Fin 3) : Stationary g γ (V i) 0 := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hz
  have he (t : ℝ) : (fun i => V i t) = vec3 (I := I) (A t) (L t) (Z t) := by
    funext i; fin_cases i <;> rfl
  have hd := stationary_derivative (metricNabla0S g B) hγ V hp
  have hv : Fin.cons (mfderiv Iᵣ I γ 0 (1:ℝ)) (vec3 (I := I) (A 0) (L 0) (Z 0)) =
      vec4 (I := I) (mfderiv Iᵣ I γ 0 (1:ℝ)) (A 0) (L 0) (Z 0) := by
    funext i; fin_cases i <;> rfl
  simp only [he,hv] at hd
  exact hd

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

omit [BoundarylessManifold I M] in
theorem primitive_form_closed (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    (f : C^∞⟮I,M;ℝ⟯) (c : ℝ) : FormClosed g J (primitiveField hk f c) := by
  intro x a z
  have he := primitive_closed hk hc f c x a z
  refine ⟨he,?_⟩
  rw [primitive_d1_symmetric hk f c x z a z,
    primitive_d1_symmetric hk f c x (J x z) a (J x z)]
  exact he

end AncientKRF.TwoPlanes
end

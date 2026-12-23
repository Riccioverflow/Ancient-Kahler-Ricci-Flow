import KRFRank.RicciHessian

/-! # Ricci commutator of a two-tensor on two eigenvectors -/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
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


open RicciIdentity.Tensor0S
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}

omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem form_ricci_identity (g : SmoothRiemannianMetric I M) (B : TF 2) (x : M) :
    Tensor0SRicciIdentityAt (metricRm13 g) (B x)
      (metricNabla0S g (metricNabla0S g B) x) := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
  refine tensor0S_ricciIdentity_of_leviCivita g (metricRm13 g) B (metricNabla0S g B)
    (B x) (metricNabla0S g B x) _ (metricCurvatureSections g).rm13Realizes rfl rfl ?_
  constructor
  · intro y X slots
    exact (Iterated.totalNabla0S_realizes 2 (metricCov g) B
      (totalNabla0S_regularity 2 (metricCov g) (metricCov_smooth g) B)) X y slots
  intro X slots
  exact (Iterated.totalNabla0S_realizes 3 (metricCov g) (metricNabla0S g B)
    (totalNabla0S_regularity 3 (metricCov g) (metricCov_smooth g)
      (metricNabla0S g B))) X x slots

omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem form_eigen_action {c : ℝ} {α : Tensor0SSpace 1 I x}
    {w : TangentSpace I x} (h : ∀ z, α (fun _ => z) = c * g.inner x w z)
    (a b l : TangentSpace I x) :
    metricRm13 g x α (vec3 a b l) = c * metricRm04 g x (vec4 a b l w) := by
  obtain ⟨X,hX,_⟩ := exists_section_with_value_and_covariantDerivative_zero (metricCov g) x a
  obtain ⟨Y,hY,_⟩ := exists_section_with_value_and_covariantDerivative_zero (metricCov g) x b
  obtain ⟨Z,hZ,_⟩ := exists_section_with_value_and_covariantDerivative_zero (metricCov g) x l
  obtain ⟨W,hW,_⟩ := exists_section_with_value_and_covariantDerivative_zero (metricCov g) x w
  have ha := (metricCurvatureSections g).rm13Realizes X Y Z x α
  have hb := (metricCurvatureSections g).rm04Realizes X Y Z W x
  rw [hX,hY,hZ,cotangentToDual_apply,h] at ha
  rw [hX,hY,hZ,hW] at hb
  exact ha.trans (congrArg (c * ·) hb.symm)

omit [BoundarylessManifold I M] in
theorem form_commutator (hk : IsKahler g J) {c d : ℝ}
    (hu : ∀ z, B x (vec2 z u) = c * g.inner x u z)
    (hv : ∀ z, B x (vec2 v z) = d * g.inner x v z) :
    let A := metricNabla0S g (metricNabla0S g B) x
    A (vec4 u v v u) - A (vec4 v u v u) = (d-c) * paperRm g x u v u v := by
  have hm := form_ricci_identity g B x u v (vec2 v u)
  have h₁ (z : TangentSpace I x) : oneFormAtSlot0S (B x) (vec2 v u) 0 (fun _ => z) =
      c * g.inner x u z := by
    rw [oneFormAtSlot0S_apply,← hu]
    congr 1
    funext i; fin_cases i <;> rfl
  have h₂ (z : TangentSpace I x) : oneFormAtSlot0S (B x) (vec2 v u) 1 (fun _ => z) =
      d * g.inner x v z := by
    rw [oneFormAtSlot0S_apply,← hv]
    congr 1
    funext i; fin_cases i <;> rfl
  have ht (a b : TangentSpace I x) : metricTraceInput (I := I) a b (vec2 v u) =
      vec4 (I := I) a b v u := by funext i; fin_cases i <;> rfl
  rw [ht,ht,curvatureAction0SAt,Fin.sum_univ_two,form_eigen_action h₁,
    form_eigen_action h₂] at hm
  have h : paperRm g x u v v u = -paperRm g x u v u v := by
    rw [(hk.identities x).pair u v v u,(hk.identities x).skew v u]
  dsimp only
  rw [hm]
  unfold paperRm at h ⊢
  change -metricRm04 g x (vec4 u v v u) = - -metricRm04 g x (vec4 u v u v) at h
  change _ = (d-c) * -metricRm04 g x (vec4 u v u v)
  change -(c * metricRm04 g x (vec4 u v v u) + d * metricRm04 g x (vec4 u v u v)) = _
  linarith only [congrArg (c * ·) h]

end AncientKRF.TwoPlanes
end

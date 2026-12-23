import KRFRank.TurnField

/-! # Covariant differentiation commutes with rotation of the tensor arguments -/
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

set_option maxHeartbeats 1000000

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
variable {s : ℕ}


omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] in
theorem turnField_two (hk : IsKahler g J) (A : TF 2) (x : M)
    (v w : TangentSpace I x) :
    turnField hk A x (vec2 v w) = A x (vec2 (J x v) (J x w)) := by
  rw [turnField_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] in
theorem turnField_d1 (hk : IsKahler g J) (A : TF s) (x : M)
    (w : TangentSpace I x) (v : Fin s → TangentSpace I x) :
    metricNabla0S g (turnField hk A) x (Fin.cons w v) =
      metricNabla0S g A x (Fin.cons w fun i => J x (v i)) := by
  obtain ⟨X,hX,_⟩ := exists_section_with_value_and_covariantDerivative_zero (metricCov g) x w
  choose V hV hn using fun i =>
    exists_section_with_value_and_covariantDerivative_zero (metricCov g) x (v i)
  let W (i : Fin s) : SmoothField I M :=
    ⟨fun y => J y (V i y),hk.smooth _ (V i).contMDiff⟩
  have hw (i) : metricCov g (W i) x = 0 := by
    ext u
    have h := hk.parallel (V i) (V i).contMDiff x u
    change metricCov g (W i) x u = J x (metricCov g (V i) x u) at h
    rw [h,hn,zero_apply,map_zero]
  have ha := Sectional.normal_derivative g (turnField hk A) V X x hn
  have hb := Sectional.normal_derivative g A W X x hw
  simp only [turnField_apply] at ha
  have he := ha.symm.trans hb
  have hv : (fun i => V i x) = v := funext hV
  have hv' : (fun i => W i x) = fun i => J x (v i) := funext fun i => congrArg (J x) (hV i)
  rw [hv,hv',hX] at he
  exact he

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] in
theorem turnField_d1_two (hk : IsKahler g J) (A : TF 2) (x : M)
    (a v w : TangentSpace I x) :
    metricNabla0S g (turnField hk A) x (vec3 a v w) =
      metricNabla0S g A x (vec3 a (J x v) (J x w)) := by
  have ht : (fun i => J x (vec2 (I := I) v w i)) = vec2 (I := I) (J x v) (J x w) := by
    funext i; fin_cases i <;> rfl
  have h (p q : TangentSpace I x) : Fin.cons a (vec2 (I := I) p q) =
      vec3 (I := I) a p q := by funext i; fin_cases i <;> rfl
  rw [← h,turnField_d1,ht,h]

end AncientKRF.TwoPlanes
end

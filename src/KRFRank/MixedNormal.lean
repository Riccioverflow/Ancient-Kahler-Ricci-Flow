import KRFRank.FiberSupport
import DifferentialGeometry.Geometry.Connection.TensorNabla.TotalPullback

/-! # A bilinear test separating an ordered pair of directions -/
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

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

local notation "TM" => TangentBundle I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentBundle I M)} {m : ℝ}


omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E]

omit [T2Space M] in
def mixedTensor (g : SmoothRiemannianMetric I M) (x : M) (u z : TangentSpace I x) :
    Tensor0SSpace 2 I x :=
  let L := g.inner x u
  ((continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearMap.comp
    (L.smulRight (g.inner x z))).uncurryLeft

omit [T2Space M] in
theorem mixedTensor_apply (g : SmoothRiemannianMetric I M) (x : M)
    (u z v w : TangentSpace I x) :
    mixedTensor g x u z (vec2 v w) = g.inner x u v * g.inner x z w := rfl

theorem normal_mixed_form (g : SmoothRiemannianMetric I M) (x : M) (u z : TangentSpace I x) :
    ∃ B : B₂, (∀ v w, formAt B x v w = g.inner x u v * g.inner x z w) ∧
      ∀ v w a, metricNabla0S g B x (vec3 a v w) = 0 := by
  obtain ⟨B,hB,hd⟩ := exists_section_with_value_and_covariantDerivative_zero
    ((metricCov g).multilinear 2) x (mixedTensor g x u z)
  refine ⟨B,fun v w => ?_,fun v w a => ?_⟩
  · change B x (vec2 v w) = _
    rw [hB,mixedTensor_apply]
  have he : vec3 (I := I) a v w = Fin.cons a (vec2 v w) := by
    funext i; fin_cases i <;> rfl
  rw [he,metricNabla0S_apply,totalNabla0SFun_apply_eq_multilinear]
  exact congrArg (fun A => (A a) (vec2 (I := I) v w)) hd

end AncientKRF.TwoPlanes
end

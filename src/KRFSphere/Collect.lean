import KRFRank.GatherMetric
import KRFSphere.Core

/-! # Rotation and isometry in normed charts for the compact factor -/
noncomputable section
open Manifold Bundle
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry

namespace AncientKRF.Sphere
open Product
open Whole Descent
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

variable {k : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

local notation "R" => 𝓘(ℝ,ℝ)
local notation "C" k => 𝓘(ℝ,CSpace k)

def rotation (U : TangentJ I M) (m : ℕ) (x : M × CSpace m)
    (v : TangentSpace (I.prod 𝓘(ℝ,CSpace m)) x) : TangentSpace (I.prod 𝓘(ℝ,CSpace m)) x :=
  (U x.1 v.1, Complex.I • v.2)

theorem collect_rotation (U : TangentJ I M) (x : M × CSpace (k+1))
    (v : TangentSpace (I.prod (C (k+1))) x) :
    let D := mfderiv (I.prod (C (k+1))) (((I.prod (C k)).prod R).prod R) (gather I M k) x
    D (rotation U (k+1) x v) =
      ((rotation U k (gather I M k x).1.1 (D v).1.1,(D v).2),-(D v).1.2) := by
  dsimp only
  rw [gather_deriv,gather_deriv]
  unfold rotation
  dsimp only
  rw [unpair_I]
  rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

attribute [local instance 3000] cspace_t2

theorem collect_metric (g : SmoothRiemannianMetric I M) :
    pullbackMetricCross (planeMetric (g.prod (euclideanMetric (E := CSpace k)))) (gather I M k) =
      g.prod (euclideanMetric (E := CSpace (k+1))) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x u v
  rw [pullbackMetricCross_inner,gather_deriv,gather_deriv]
  simp only [planeMetric,SmoothRiemannianMetric.prod_inner]
  simp only [euclideanMetric_inner]
  have he := unpair_inner (k := k) u.2 v.2
  have hr (s t : ℝ) : ⟪s,t⟫ = s*t := by simp [mul_comm]
  change g.inner x.1 u.1 v.1 + ⟪(unpair k u.2).1.1,(unpair k v.2).1.1⟫ +
    ⟪(unpair k u.2).1.2,(unpair k v.2).1.2⟫ + ⟪(unpair k u.2).2,(unpair k v.2).2⟫ =
    g.inner x.1 u.1 v.1 + ⟪(u.2 : CSpace (k+1)),v.2⟫
  rw [he,hr,hr]
  ring

end AncientKRF.Sphere
end

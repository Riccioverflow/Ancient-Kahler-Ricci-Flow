import KRFRank.LeafDifferential
import KRFRank.LeafMetric
import KRFRank.RotationSplit
import KRFFactor.Block

/-! # Both surface retractions respect the complex structures -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] 
  {J : TangentJ (𝓡 n) M}


open TwoPlanes Rectangles
open Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent


attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) M}

local notation "V₂" => EuclideanSpace ℝ (Fin 2)
namespace TwoPlanes.PlaneOrder
variable {D : PlaneOrder g J} {c : ℝ} {m : M → M → M}


local notation "I₂" => ModelWithCorners.prod (𝓡 n) (𝓡 n)
local notation "I₄" => ModelWithCorners.prod (𝓡 2) (𝓡 2)

variable {N X : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
  [IsManifold (𝓡 2) ∞ N] [T2Space N] [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] [T2Space X]
  {e : (N × X) ≃ₘ⟮(𝓡 2).prod (𝓡 2),𝓡 n⟯ M}

open Factor
namespace MetricProduct


omit [IsManifold (𝓡 2) ∞ N] [T2Space N] [IsManifold (𝓡 2) ∞ X] [T2Space X] in
theorem rotate_projector (h : D.reflection.MetricProduct c m) (hd : Module.finrank ℝ En = 4)
    (hk : IsKahler g J) (he : ∀ x y, m (e x) (e y) = e (x.1,y.2))
    (z : N × X) (v : TangentSpace I₄ z) :
    Descent.cross e J z (v.1,0) = ((Descent.cross e J z v).1,0) := by
  apply (e.mfderivToContinuousLinearEquiv (by simp) z).injective
  change mfderiv I₄ I₁ e z (Descent.cross e J z (v.1,0)) =
    mfderiv I₄ I₁ e z ((Descent.cross e J z v).1,0)
  rw [Descent.cross_apply,← h.left_deriv he z v,← h.left_deriv he z (Descent.cross e J z v),
    Descent.cross_apply]
  rw [TangentReflection.project_apply,TangentReflection.project_apply,
    TangentReflection.linear_apply,TangentReflection.linear_apply]
  dsimp only [reflection]
  rw [D.commutes hk hd,
    map_smul,map_add,map_smul]

theorem complex_product [PreconnectedSpace N] [PreconnectedSpace X]
    (h : D.reflection.MetricProduct c m) (hd : Module.finrank ℝ En = 4) (hk : IsKahler g J)
    (he : ∀ x y, m (e x) (e y) = e (x.1,y.2)) (p : N) (q : X) :
    ∃ (A : TangentJ (𝓡 2) N) (B : TangentJ (𝓡 2) X), Preserves e J A B := by
  have hu := Descent.kahler_cross e hk
  rw [h.fixed_blocks he p q] at hu
  obtain ⟨A,B,hAB⟩ := split_rotation hu (rotate_projector h hd hk he) p q
  refine ⟨A,B,fun z v => ?_⟩
  rw [← hAB]
  exact Descent.cross_apply e J z v

end MetricProduct
end TwoPlanes.PlaneOrder
end AncientKRF
end

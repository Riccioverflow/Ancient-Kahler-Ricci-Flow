import KRFRank.ExchangePropagation
import KRFRank.AutomaticProduct
import KRFRank.RepeatProjection

/-! # The projection of a holomorphic product belongs to the null blocks -/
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

open TwoPlanes Rectangles
open Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) M}

namespace Rectangles
variable {m : M → M → M}

local notation "I₂" => ModelWithCorners.prod (𝓡 n) (𝓡 n)
variable {k j : ℕ}
local notation "I₄" => ModelWithCorners.prod (𝓡 k) (𝓡 j)

variable {N X : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [IsManifold (𝓡 k) ∞ N] [T2Space N] [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin j)) X] [IsManifold (𝓡 j) ∞ X] [T2Space X]
  {e : (N × X) ≃ₘ⟮(𝓡 k).prod (𝓡 j),𝓡 n⟯ M}

open Factor

variable {J : TangentJ (𝓡 n) M} {A : TangentJ (𝓡 k) N} {B : TangentJ (𝓡 j) X}

theorem coordEnd_null (hi : Rigid (g.prod g) (exchange m))
    (he : ∀ x y, m (e x) (e y) = e (x.1,y.2)) (hj : Preserves e J A B) (p : M) :
    NullBlock g J (x := p) (coordEnd m p) := by
  have hs : Function.Surjective (e : N × X → M) := e.surjective
  obtain ⟨z,rfl⟩ := hs p
  let P : TangentSpace I₁ (e z) →L[ℝ] TangentSpace I₁ (e z) := coordEnd (n := n) m (e z)
  change NullBlock g J (x := e z) P
  let D := e.mfderivToContinuousLinearEquiv (by simp) z
  let g₁ := sliceLeft (pullbackMetricCross g e) z.2
  let g₂ := sliceRight (pullbackMetricCross g e) z.1
  have hg : pullbackMetricCross g e = g₁.prod g₂ := blocks_of_exchange hi he z.1 z.2
  have hp (v : TangentSpace I₄ z) : P (D v) = D (v.1,0) :=
    coordEnd_apply hi he z v
  have hq (v w : TangentSpace I₄ z) :
      g.inner (e z) (D v) (D w) = g₁.inner z.1 v.1 w.1 + g₂.inner z.2 v.2 w.2 := by
    rw [← SmoothRiemannianMetric.prod_inner g₁ g₂ z v w,← hg,pullbackMetricCross_inner]
    rfl
  constructor
  · intro u v
    obtain ⟨u,rfl⟩ := D.surjective u
    obtain ⟨v,rfl⟩ := D.surjective v
    rw [hp,hp,hq,hq]
    simp
  · intro u
    obtain ⟨u,rfl⟩ := D.surjective u
    rw [hp,hp]
  intro u v
  obtain ⟨u,rfl⟩ := D.surjective u
  obtain ⟨v,rfl⟩ := D.surjective v
  have hv : D v - D (v.1,0) = D (0,v.2) := by
    rw [← map_sub]
    congr 1
    exact Prod.ext (sub_self _) (sub_zero _)
  have hJ (w : TangentSpace I₄ z) :
      J (e z) (D w) = D (A z.1 w.1,B z.2 w.2) := (hj z w).symm
  rw [hp,hp,hv,bisec,paperRm,hJ,hJ]
  simp only [map_zero]
  have hh := metricRm04Standard_pullbackCross g e z (u.1,0) (A z.1 u.1,0) (0,v.2) (0,B z.2 v.2)
  rw [hg,metricRm04StandardAt_apply,metricRm04At_productMetric_apply] at hh
  rw [neg_eq_zero]
  apply hh.symm.trans
  exact (congrArg₂ (· + ·) ((metricRm04At g₁ z.1).map_coord_zero 2 rfl)
    ((metricRm04At g₂ z.2).map_coord_zero 0 rfl)).trans (zero_add _)

end Rectangles
end AncientKRF
end

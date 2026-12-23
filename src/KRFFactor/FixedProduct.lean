import KRFFactor.ProductNormal
import KRFFactor.SliceMetric

/-! # Backwards persistence of a holomorphic product with a compact first factor -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.DifferentialForm (ofCotangent exteriorDerivative exteriorDerivative_ofCotangent_apply)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

namespace AncientKRF.Factor
set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M}
  {J : TangentJ I M}

open Sphere
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
variable [I.Boundaryless] {f : M → ℝ}
open DifferentialGeometry.DifferentialForm (pullback exteriorDerivative_pullback pullback_apply)

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {N : Type*} [TopologicalSpace N] [ChartedSpace D N] [IsManifold 𝓘(ℝ,D) ∞ N]
  [T2Space N] [SigmaCompactSpace N] [CompactSpace N]
  {a : SmoothRiemannianMetric 𝓘(ℝ,D) N} {A : TangentJ 𝓘(ℝ,D) N}
  {ι : N → M}
local notation "I₂" => 𝓘(ℝ,D)

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {X : Type*} [TopologicalSpace X] [ChartedSpace L X] [IsManifold 𝓘(ℝ,L) ∞ X] [T2Space X]
  {b : SmoothRiemannianMetric 𝓘(ℝ,L) X} {B : TangentJ 𝓘(ℝ,L) X}
  {pr : M → X}

local notation "I₃" => 𝓘(ℝ,L)
variable [CompleteSpace D] [CompleteSpace L] [SigmaCompactSpace X] [SigmaCompactSpace M]
    {U : TangentJ ((𝓘(ℝ,D)).prod (𝓘(ℝ,L))) (N × X)}
    {F : AncientFlow I M}



variable [ConnectedSpace N] [ConnectedSpace X]

/-- No noncollapsing or curvature upper bound is needed for this step. -/
theorem fixed_product (e : (N × X) ≃ₘ⟮(𝓘(ℝ,D)).prod (𝓘(ℝ,L)),I⟯ M)
    (he : pullbackMetricCross (F.S.metric 0) e = a.prod b)
    (hj : Preserves e J A B)
    (hk : ∀ t ≤ 0, IsKahler (F.S.metric t) J)
    (hb : ∀ t ≤ 0, ∀ p, BKAt (F.S.metric t) J p) :
    ∃ (a' : ℝ → SmoothRiemannianMetric I₂ N) (b' : ℝ → SmoothRiemannianMetric I₃ X),
      a' 0 = a ∧ b' 0 = b ∧
      ∀ t ≤ 0, pullbackMetricCross (F.S.metric t) e = (a' t).prod (b' t) := by
  let p := Classical.arbitrary N
  let q := Classical.arbitrary X
  let Q (t : ℝ) := pullbackMetricCross (F.S.metric t) e
  have hu : ∀ z v, Descent.cross e J z v = (A z.1 v.1,B z.2 v.2) := by
    intro z v
    apply (e.mfderivToContinuousLinearEquiv (by simp) z).injective
    exact (Descent.cross_apply e J z v).trans (hj z v).symm
  have h₀ := Descent.kahler_cross e (hk 0 le_rfl)
  rw [he] at h₀
  refine ⟨fun t => sliceLeft (Q t) q,fun t => sliceRight (Q t) p,?_,?_,?_⟩
  · simp only [Q,he]
    exact (slices_prod a b p q).1
  · simp only [Q,he]
    exact (slices_prod a b p q).2
  · intro t ht
    exact (product_orthogonal_past e he hj hk hb t ht).product
      (Descent.kahler_cross e (hk t ht)) h₀ hu p q

end AncientKRF.Factor
end

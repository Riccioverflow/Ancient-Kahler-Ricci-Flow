import FullKRF.ModelActions
import FullKRF.RealFiberDistance

/-! # Two metric quotients of the same action are isometric -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u v
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}
omit [T2Space M] [SigmaCompactSpace M]
open Conjugacy
attribute [local instance] RealPresentation.finite
variable {k m j : ℕ} {A : RealFactor.{u} k}


structure ModelProjection (S : Set (A.rotations m))
    (g : SmoothRiemannianMetric (𝓡 n) M) (pr : A.total m → M) : Prop where
  surj : Function.Surjective pr
  same : ∀ x y, pr x = pr y ↔ ∃ a ∈ S, A.rotate a y = x
  upper : ∀ x y, riemannianEDistOf g (pr x) (pr y) ≤ riemannianEDistOf (A.bar m) x y
  lower : ∀ x y c, (∀ z, pr z = pr y → c ≤ riemannianEDistOf (A.bar m) x z) →
    c ≤ riemannianEDistOf g (pr x) (pr y)

namespace ModelProjection
variable {S : Set (A.rotations m)} {pr : A.total m → M}
    {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin j)) Y]
    [IsManifold (𝓡 j) ∞ Y] {H : SmoothRiemannianMetric (𝓡 j) Y} {τ : A.total m → Y}

theorem le (p : ModelProjection S G pr) (q : ModelProjection S H τ) (x y : A.total m) :
    riemannianEDistOf H (τ x) (τ y) ≤ riemannianEDistOf G (pr x) (pr y) := by
  apply p.lower
  intro z hz
  rw [← (q.same z y).mpr ((p.same z y).mp hz)]
  exact q.upper x z

theorem isometric (p : ModelProjection S G pr) (q : ModelProjection S H τ) :
    ∃ e : M ≃ Y, ∀ x y, riemannianEDistOf H (e x) (e y) = riemannianEDistOf G x y := by
  let f := fun x => τ (p.surj x).choose
  let h := fun y => pr (q.surj y).choose
  have hf (z : A.total m) : f (pr z) = τ z :=
    (q.same _ _).mpr ((p.same _ _).mp (p.surj (pr z)).choose_spec)
  have hh (z : A.total m) : h (τ z) = pr z :=
    (p.same _ _).mpr ((q.same _ _).mp (q.surj (τ z)).choose_spec)
  refine ⟨⟨f,h,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨z,rfl⟩ := p.surj x
    rw [hf,hh]
  · intro y
    obtain ⟨z,rfl⟩ := q.surj y
    rw [hh,hf]
  intro x y
  obtain ⟨z,rfl⟩ := p.surj x
  obtain ⟨w,rfl⟩ := p.surj y
  change riemannianEDistOf H (f (pr z)) (f (pr w)) = _
  rw [hf,hf]
  exact le_antisymm (p.le q z w) (q.le p z w)

end ModelProjection

end Paper
end AncientKRF
end

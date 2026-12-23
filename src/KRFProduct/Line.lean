import KRFProduct.Move

/-! # Common unit fields and their dual forms. -/
noncomputable section
open Bundle Manifold Set Function Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
namespace AncientKRF.Product
set_option maxHeartbeats 900000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [CompleteSpace F] {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

structure CommonUnit (g : ℝ → SmoothRiemannianMetric I M) (X : SmoothField I M) : Prop where
  unit : ∀ x, (g 0).inner x (X x) (X x) = 1
  parallel : ∀ t, ParallelField (g t) X
  dual : ∀ t x, ∀ v : TangentSpace I x, (g t).inner x (X x) v = (g 0).inner x (X x) v

omit [CompleteSpace E] [CompleteSpace F] in
theorem pairing_image (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I,J⟯ N)
    (x : M) (v w : TangentSpace I x) :
    (pullbackMetricCross g Φ.symm).inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w)
      = g.inner x v w := by
  have e : pullbackMetricCross (pullbackMetricCross g Φ.symm) Φ = g := by
    rw [pullbackMetricCross_trans, Diffeomorph.self_trans_symm, pullbackMetricCross_refl]
  exact congrArg (fun h => h.inner x v w) e

omit [CompleteSpace E] in
theorem CommonUnit.image {g : ℝ → SmoothRiemannianMetric I M} {X : SmoothField I M}
    (h : CommonUnit g X) (Φ : M ≃ₘ⟮I,J⟯ N) :
    CommonUnit (fun t => pullbackMetricCross (g t) Φ.symm) (pushFwdSectionCross Φ X) := by
  refine ⟨?_,fun t => parallel_image (g t) Φ X (h.parallel t),?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := (show Surjective (Φ : M → N) from Φ.surjective) y
    rw [pushFwdSectionCross_apply_at_image Φ X x, pairing_image, h.unit]
  · intro t y
    obtain ⟨x,rfl⟩ := (show Surjective (Φ : M → N) from Φ.surjective) y
    intro v
    have sur : Surjective (mfderiv I J Φ x) :=
      (Φ.mfderivToContinuousLinearEquiv (x := x) (by simp)).surjective
    obtain ⟨w,rfl⟩ := sur v
    rw [pushFwdSectionCross_apply_at_image Φ X x, pairing_image, pairing_image, h.dual]

end AncientKRF.Product

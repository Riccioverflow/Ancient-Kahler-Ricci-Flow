import KRFProduct.Result

/-! # Transport of the parallel complex structure between different models. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph

namespace AncientKRF.Descent
set_option maxHeartbeats 900000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [CompleteSpace F] {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

open Product

def cross (Φ : M ≃ₘ⟮I,J⟯ N) (A : TangentJ J N) : TangentJ I M :=
  fun x =>
    let D := (Φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
    D.symm.toLinearMap.comp ((A (Φ x)).comp D.toLinearMap)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [CompleteSpace E] [CompleteSpace F]
  [IsManifold I ∞ M] [IsManifold J ∞ N] [T2Space M] [T2Space N] in
theorem cross_apply (Φ : M ≃ₘ⟮I,J⟯ N) (A : TangentJ J N) (x : M)
    (v : TangentSpace I x) :
    mfderiv I J Φ x (cross Φ A x v) = A (Φ x) (mfderiv I J Φ x v) := by
  let D := (Φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  exact D.apply_symm_apply _

variable {g : SmoothRiemannianMetric J N} {A : TangentJ J N}

omit [T2Space M] [T2Space N] [FiniteDimensional ℝ E] in
theorem cross_smooth (Φ : M ≃ₘ⟮I,J⟯ N) (k : IsKahler g A) (Y : SmoothField I M) :
    ContMDiff I (I.prod 𝓘(ℝ,E)) ∞ (T% fun x => cross Φ A x (Y x)) := by
  let W := pushFwdSectionCross Φ Y
  let V := pushFwdSectionCross Φ.symm (k.rotate W)
  have eq : (fun x => cross Φ A x (Y x)) = (V : ∀ x : M, TangentSpace I x) := by
    funext x
    apply (Φ.mfderivToContinuousLinearEquiv (x := x) (by simp)).injective
    change mfderiv I J Φ x (cross Φ A x (Y x)) = mfderiv I J Φ x (V x)
    rw [cross_apply, push_back Φ (k.rotate W)]
    exact congrArg (A (Φ x)) (pushFwdSectionCross_apply_at_image Φ Y x).symm
  have h := V.contMDiff
  rw [← eq] at h
  exact h

omit [T2Space N] in
theorem kahler_cross (Φ : M ≃ₘ⟮I,J⟯ N) (k : IsKahler g A) :
    IsKahler (pullbackMetricCross g Φ) (cross Φ A) := by
  refine ⟨?_,?_,fun Y hY => cross_smooth Φ k ⟨Y,hY⟩,?_⟩
  · intro x v
    have inj : Function.Injective (mfderiv I J Φ x) :=
      (Φ.mfderivToContinuousLinearEquiv (x := x) (by simp)).injective
    apply inj
    rw [cross_apply,cross_apply,k.square,map_neg]
  · intro x v w
    rw [pullbackMetricCross_inner, pullbackMetricCross_inner, cross_apply, cross_apply,
      k.orthogonal]
  · intro Y hY x v
    let W : SmoothField I M := ⟨Y,hY⟩
    let V : SmoothField I M := ⟨fun z => cross Φ A z (Y z),cross_smooth Φ k W⟩
    have eq : pushFwdSectionCross Φ V = k.rotate (pushFwdSectionCross Φ W) := by
      ext y
      obtain ⟨z,rfl⟩ := (show Function.Surjective (Φ : M → N) from Φ.surjective) y
      rw [pushFwdSectionCross_apply_at_image]
      change mfderiv I J Φ z (cross Φ A z (W z)) = A (Φ z) (pushFwdSectionCross Φ W (Φ z))
      rw [cross_apply, pushFwdSectionCross_apply_at_image]
    have inj : Function.Injective (mfderiv I J Φ x) :=
      (Φ.mfderivToContinuousLinearEquiv (x := x) (by simp)).injective
    apply inj
    change mfderiv I J Φ x (metricCov (pullbackMetricCross g Φ) V x v) =
      mfderiv I J Φ x (cross Φ A x (metricCov (pullbackMetricCross g Φ) W x v))
    rw [cross_apply,metricCov_pullbackCross g Φ V,metricCov_pullbackCross g Φ W,eq]
    exact k.parallel _ (pushFwdSectionCross Φ W).contMDiff _ _

end AncientKRF.Descent

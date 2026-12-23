import KRFRank.GradientCancellation

/-! # Scalar curvature controls parallel curvature in the product case -/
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
open Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1700000

variable {x : M} {e : Fin 4 → TangentSpace I x}

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
set_option backward.isDefEq.respectTransparency false


theorem VanishingMixed.component_zero (h : VanishingMixed g x e) (he : Adapted g J x e)
    (hd : Module.finrank ℝ E = 4) (hz : metricNabla0S g (metricRicci g) x = 0)
    (p i j k l : Fin 4) : dRm g x (e p) (e i) (e j) (e k) (e l) = 0 := by
  by_cases hij : i = partner j
  · by_cases hkl : k = partner l
    · by_cases hp : firstPlane p = firstPlane i
      · by_cases hq : firstPlane p = firstPlane k
        · have ha : k = i ∨ l = i :=
            (show ∀ i k l : Fin 4, k = partner l → firstPlane i = firstPlane k →
              k = i ∨ l = i by decide) i k l hkl (hp.symm.trans hq)
          have hr (w : TangentSpace I x) : dRm g x (e p) (e i) (e j) w (e i) = 0 := by
            rw [hij,← h.single he hd,dRic,hz]
            rfl
          rcases ha with rfl|rfl
          · rw [dRm_pair,dRm_skew,dRm_pair,hr,neg_zero]
          exact hr _
        rw [dRm_pair,h.transverse he hq]
      exact h.transverse he hp _ _ _
    rw [dRm_pair,h.other he hkl]
  exact h.other he hij _ _ _

theorem VanishingMixed.parallel_of_scalar (h : VanishingMixed g x e) (he : Adapted g J x e)
    (hd : Module.finrank ℝ E = 4) (hz : gradientFun g (metricScalarAt g) x = 0) :
    metricNabla0S g (metricRm04 g) x = 0 := by
  have hr : metricNabla0S g (metricRicci g) x = 0 := by
    apply (FiberMetric.normSq0S_eq_zero_iff g x 3 _).mp
    have hq := h.gradient_eq he hd
    rw [hz,map_zero] at hq
    linarith only [hq]
  obtain ⟨f,rfl⟩ := he.basis hd
  apply (FiberMetric.normSq0S_eq_zero_iff g x 5 _).mp
  rw [normSq0S_identity_eq_sum_sq g x 5 f (metricInverseInBasis_of_orthonormal g f he.orth)]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hi := h.component_zero he hd hr (a 0) (a 1) (a 2) (a 3) (a 4)
  rw [dRm_eq_vec] at hi
  simp only [component0S_apply]
  have hm : (fun i => f (a i)) = vec5 (I := I) (f (a 0)) (f (a 1)) (f (a 2)) (f (a 3)) (f (a 4)) :=
    by funext i; fin_cases i <;> rfl
  rw [hm,hi]
  norm_num

theorem Adapted.scalar_of_parallel (he : Adapted g J x e) (hd : Module.finrank ℝ E = 4)
    (hp : metricNabla0S g (metricRm04 g) x = 0) :
    gradientFun g (metricScalarAt g) x = 0 := by
  have hh (a : TangentSpace I x) : mvfderiv (I := I) (metricScalarAt g) x a = 0 := by
    rw [he.dScalar_trace hd]
    apply Finset.sum_eq_zero
    intro i _
    rw [he.dRic_trace hd]
    apply Finset.sum_eq_zero
    intro k _
    rw [dRm,hp]
    rfl
  by_contra hn
  have h := g.pos _ _ hn
  rw [inner_gradientFun,hh] at h
  exact lt_irrefl _ h

end AncientKRF.TwoPlanes
end

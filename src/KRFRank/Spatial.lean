import KRFRank.NormalMaximum
import KRFRank.Reaction

/-! # The spatial inequality at a null complex line -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1800000


theorem nonpos (hk : IsKahler g J) (p : M) (hb : BKAt g J p) (x : TangentSpace I p) :
    metricRm04 g p (vec4 x (J p x) x (J p x)) ≤ 0 := by
  have h := (complexBK_iff (hk.identities p)).mp hb x x
  simpa only [bisec, paperRm, metricRm04StandardAt_apply, neg_nonneg, metricRm04_apply] using h

theorem spatial (hk : IsKahler g J) (hb : ∀ p, BKAt g J p) {p : M} {x : TangentSpace I p}
    (hn : bisec (paperRm g p) (J p) x x = 0) :
    roughLap0SField g (metricRm04 g) p (vec4 x (J p x) x (J p x)) ≤ 0 := by
  obtain ⟨X,hp,hX⟩ := exists_section_with_value_and_covariantDerivative_zero (metricCov g) p x
  let Y : ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
    ⟨fun y => J y (X y), hk.smooth X X.contMDiff⟩
  have hY : metricCov g Y p = 0 := by
    ext u
    refine (hk.parallel X X.contMDiff p u).trans ?_
    change J p (metricCov g X p u) = 0
    rw [hX, zero_apply, map_zero]
  let V := ![X,Y,X,Y]
  have hv (i : Fin 4) : metricCov g (V i) p = 0 := by
    fin_cases i
    · exact hX
    · exact hY
    · exact hX
    · exact hY
  have he (y : M) : (fun i => V i y) = vec4 (X y) (J y (X y)) (X y) (J y (X y)) := by
    funext i
    fin_cases i <;> rfl
  have he' := he p
  rw [hp] at he'
  have hker (i : Fin 4) (w : TangentSpace I p) :
      metricRm04 g p (Function.update (fun j => V j p) i w) = 0 := by
    rw [he', metricRm04_apply]
    exact slots hk (hb p) hn i w
  have hm : IsLocalMax (fun y => metricRm04 g y (fun i => V i y)) p := by
    apply Filter.Eventually.of_forall
    intro y
    simp only [he, hp]
    refine (nonpos hk y (hb y) (X y)).trans_eq ?_
    symm
    simpa only [bisec, paperRm, metricRm04StandardAt_apply, neg_eq_zero, metricRm04_apply] using hn
  unfold roughLap0SField covDiv0SField
  rw [metricTraceFirstTwoField_apply_orthonormal_basis g _ (frame g p), ← he']
  exact Finset.sum_nonpos (fun _ _ => normal_maximum g _ V p hv hker hm _)

end AncientKRF.Sectional
end

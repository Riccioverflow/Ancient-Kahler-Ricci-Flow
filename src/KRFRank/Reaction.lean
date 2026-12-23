import KRFRank.Contraction
import DifferentialGeometry.Geometry.Curvature.RicciAction

/-! # Strict reaction and vanishing drift at a null holomorphic plane -/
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


omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
theorem frame (g : SmoothRiemannianMetric I M) (p : M)
    (i j : Fin (Module.finrank ℝ E)) :
    g.inner p (smoothOrthoFrameBasis g p i) (smoothOrthoFrameBasis g p j) =
      if i = j then 1 else 0 := by
  let : NeZero (Module.finrank ℝ E) :=
    ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
  simp only [smoothOrthoFrameBasis_apply]
  exact smoothOrthoFrame_orthonormal_at_center g p i j

theorem reaction (hk : IsKahler g J) {p : M} (hb : BKAt g J p) {x : TangentSpace I p}
    (hn : bisec (paperRm g p) (J p) x x = 0) (hr : 0 < ricciTensor g p x x) :
    0 < curvatureQuadraticCombination g (metricRm04 g) p (vec4 x (J p x) x (J p x)) := by
  let b := smoothOrthoFrameBasis g p
  have alg := hk.identities p
  have bk := (complexBK_iff alg).mp hb
  rw [combination g p b (frame g p)]
  simp_rw [alg.null_reaction (paperRm_smul g p) bk hn]
  have hs := sectional_trace g p x b (frame g p)
  rw [metricRicciAt_apply_eq_ricciTensor] at hs
  obtain ⟨i,hi⟩ : ∃ i, paperRm g p x (b i) x (b i) ≠ 0 := by
    by_contra! h
    exact hr.ne (by rw [← hs, Finset.sum_eq_zero (fun i _ => h i)])
  refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    ⟨i, Finset.mem_univ _, ?_⟩
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ _,
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hi) (by positivity)⟩

theorem slots (hk : IsKahler g J) {p : M} (hb : BKAt g J p) {x : TangentSpace I p}
    (hn : bisec (paperRm g p) (J p) x x = 0) (i : Fin 4) (w : TangentSpace I p) :
    metricRm04At g p (Function.update (vec4 x (J p x) x (J p x)) i w) = 0 := by
  have a := hk.identities p
  have h := a.bisec_null (paperRm_smul g p) ((complexBK_iff a).mp hb) hn
  have e1 : paperRm g p w (J p x) x (J p x) = 0 := (a.exchange x w _ _).trans (h w)
  have e2 := h (J p w)
  rw [a.square, a.neg₂, neg_eq_zero] at e2
  have e3 := (a.pair x (J p x) w (J p x)).trans e1
  have e4 := (a.pair x (J p x) x w).trans e2
  simp only [paperRm, neg_eq_zero, metricRm04StandardAt_apply] at e1 e2 e3 e4
  fin_cases i
  · convert e1 using 2; funext j; fin_cases j <;> rfl
  · convert e2 using 2; funext j; fin_cases j <;> rfl
  · convert e3 using 2; funext j; fin_cases j <;> rfl
  · convert e4 using 2; funext j; fin_cases j <;> rfl

theorem drift (hk : IsKahler g J) {p : M} (hb : BKAt g J p) {x : TangentSpace I p}
    (hn : bisec (paperRm g p) (J p) x x = 0) :
    ricciDrift g p (vec4 x (J p x) x (J p x)) = 0 := by
  rw [ricciDrift_apply]
  have h := slots hk hb hn
  have z1 := h 0 (ricciSharp g p x)
  have z2 := h 1 (ricciSharp g p (J p x))
  have z3 := h 2 (ricciSharp g p x)
  have z4 := h 3 (ricciSharp g p (J p x))
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_).trans
    (show (0:ℝ)+0+0+0 = 0 by norm_num)
  · convert z1 using 2; funext j; fin_cases j <;> rfl
  · convert z2 using 2; funext j; fin_cases j <;> rfl
  · convert z3 using 2; funext j; fin_cases j <;> rfl
  · convert z4 using 2; funext j; fin_cases j <;> rfl

end AncientKRF.Sectional
end

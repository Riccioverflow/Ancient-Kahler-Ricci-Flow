import KRFRank.NormalSlots

/-! # The spatial maximum test for a tensor on normal slots -/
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
  [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1800000


open TensorNabla.Iterated TensorNabla.Regularity
open HomBundle.General
variable {s : ℕ}

local notation "VF" => ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)
local notation "TF" => Field.Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)


omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
private theorem sum_zero_derivative {p : M} (u : TangentSpace I p)
    (f : Fin s → M → ℝ)
    (hf : ∀ i, MDifferentiableAt I 𝓘(ℝ,ℝ) (f i) p ∧ mvfderiv (I := I) (f i) p u = 0)
    (t : Finset (Fin s)) :
    MDifferentiableAt I 𝓘(ℝ,ℝ) (fun y => ∑ i ∈ t, f i y) p ∧
      mvfderiv (I := I) (fun y => ∑ i ∈ t, f i y) p u = 0 := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨mdifferentiableAt_const, by simp [mvfderiv]⟩
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact ⟨(hf i).1.add ih.1, by
      change mvfderiv (I := I) (f i + fun y => ∑ j ∈ t, f j y) p u = 0
      rw [mvfderiv_add (hf i).1 ih.1, add_apply, (hf i).2, ih.2, add_zero]⟩

omit [CompleteSpace E] [I.Boundaryless] in
theorem second_derivative (g : SmoothRiemannianMetric I M) (T : TF s)
    (V : Fin s → VF) (X : VF) (p : M) (hV : ∀ i, metricCov g (V i) p = 0)
    (hX : metricCov g X p = 0)
    (hn : ∀ i (w : TangentSpace I p), T p (Function.update (fun j => V j p) i w) = 0) :
    mvfderiv (I := I) (fun y => mvfderiv (I := I)
        (fun z => T z (fun i => V i z)) y (X y)) p (X p) =
      metricNabla0S g (metricNabla0S g T) p
        (Fin.cons (X p) (Fin.cons (X p) (fun i => V i p))) := by
  let W : Fin (s+1) → VF := Fin.cons X V
  have hw (y : M) : (fun j => W j y) = Fin.cons (X y) (fun i => V i y) := by
    funext j
    cases j using Fin.cases <;> simp [W]
  have hw' (j) : metricCov g (W j) p = 0 := by
    cases j using Fin.cases <;> simp [W, hX, hV]
  let A := fun y => metricNabla0S g T y (fun i => W i y)
  let B := fun (i : Fin s) (y : M) =>
    T y (Function.update (fun j => V j y) i (metricCov g (V i) y (X y)))
  have ha : MDifferentiableAt I 𝓘(ℝ,ℝ) A p :=
    (tensor0SField_eval_smooth_slots_contMDiffAt (metricNabla0S g T) W p).mdifferentiableAt (by simp)
  have hb := sum_zero_derivative (X p) B (correction g T V X p hV hn) Finset.univ
  have he : (fun y => mvfderiv (I := I) (fun z => T z (fun i => V i z)) y (X y)) =
      A + (fun y => ∑ i, B i y) := by
    funext y
    have h : TotalNabla0SRealizes s (metricCov g) T (metricNabla0S g T) :=
      totalNabla0S_realizes s (metricCov g) T _
    dsimp only [Pi.add_apply, A]
    rw [hw, h.eval_smooth_slots X V y]
    exact (sub_add_cancel _ _).symm
  rw [he, mvfderiv_add ha hb.1, add_apply, hb.2, add_zero, ← hw p]
  exact normal_derivative g _ W X p hw'

omit [CompleteSpace E] in
theorem normal_maximum (g : SmoothRiemannianMetric I M) (T : TF s)
    (V : Fin s → VF) (p : M) (hV : ∀ i, metricCov g (V i) p = 0)
    (hn : ∀ i (w : TangentSpace I p), T p (Function.update (fun j => V j p) i w) = 0)
    (hm : IsLocalMax (fun y => T y (fun i => V i y)) p) (u : TangentSpace I p) :
    metricNabla0S g (metricNabla0S g T) p (metricTraceInput (I := I) u u (fun i => V i p)) ≤ 0 := by
  let f := fun y => T y (fun i => V i y)
  obtain ⟨X,hp,hX⟩ := exists_section_with_value_and_covariantDerivative_zero (metricCov g) p u
  subst u
  have hf : ContMDiffAt I 𝓘(ℝ,ℝ) 2 f p :=
    (tensor0SField_eval_smooth_slots_contMDiffAt T V p).of_le (by decide)
  have hσ : ContMDiffAt I (I.prod 𝓘(ℝ,ℝ)) 2 (T% f) p :=
    (contMDiffAt_section_iff (F := ℝ) (E := Bundle.Trivial M ℝ) p).mpr hf
  have h := hm.hessian_trivial_nonpos (metricCov g) hf BoundarylessManifold.isInteriorPoint (X p)
  rw [CovariantDerivative.hessian_apply_of_contMDiffAt (Y := ⇑X) _ (by infer_instance) _
    hσ (X.contMDiff.mdifferentiableAt (by simp)), hX, zero_apply, map_zero, sub_zero] at h
  have eq : metricTraceInput (I := I) (X p) (X p) (fun i => V i p) =
      Fin.cons (X p) (Fin.cons (X p) (fun i => V i p)) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> rfl
  rw [eq, ← second_derivative g T V X p hV hX hn]
  exact h

end AncientKRF.Sectional
end

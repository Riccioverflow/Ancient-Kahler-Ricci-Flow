import KRFSplitting.Spatial

/-! # The heat equation of the pulled Ricci tensor with its actual induced connection. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 900000

open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open Set
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open CovariantDerivative

namespace RicciGauge
variable (G : RicciGauge S)

open DifferentialGeometry.Geometry.TensorField

def pullCov (t : ℝ) : CovariantDerivative I E (TangentSpace I : M → Type _) :=
  CovariantDerivative.pullbackFiberwiseLinearEquiv
    (fun x => (G.U t x).toLinearEquiv)
    ((G.smooth_slice t).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).clm_bundle_map
    (metricCov (S.metric t))

def pulledForm (t : ℝ) (x : M) : Tensor0SSpace 2 I x :=
  tensor0SPullbackCLE 2 (G.U t x).toLinearEquiv (metricRicci (S.metric t) x)

omit [I.Boundaryless] in
theorem form_eval (t : ℝ) (x : M) (v w : TangentSpace I x) :
    G.pulledForm t x (vec2 v w) =
      ricciTensor (S.metric t) x (G.U t x v) (G.U t x w) := by
  rw [pulledForm, tensor0SPullbackCLE_apply, tensor0SPullbackCLM_apply]
  have hvec : (fun i => (G.U t x).toLinearEquiv (vec2 v w i)) =
      vec2 (G.U t x v) (G.U t x w) := by
    funext i
    fin_cases i <;> rfl
  rw [hvec, ← metricRicciAt_apply_eq_ricciTensor]
  rfl

omit [I.Boundaryless] in
theorem form_laplacian (t : ℝ) (x : M) (v w : TangentSpace I x) :
    rawBundleConnLap (S.metric t) ((G.pullCov t).multilinear 2)
        (G.pulledForm t) x (vec2 v w) =
      lapRic S t x (G.U t x v) (G.U t x w) := by
  have h := rawBundleConnLap_pullback_metricRicci_eq_roughLap0STensor
    (S.metric t) (G.U t) ((G.smooth_slice t).of_le (by simp)) x
  refine (congrArg (fun A : Tensor0SSpace 2 I x => A (vec2 v w)) h).trans ?_
  rw [lapRic_rough]
  rw [tensor0SPullbackCLE_apply, tensor0SPullbackCLM_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

variable [SigmaCompactSpace M]

theorem form_heat (h : EternalKappaSolution S J κ) (t : ℝ) (x : M)
    (v w : TangentSpace I x) :
    HasDerivAt (fun s => G.pulledForm s x (vec2 v w))
      (rawBundleConnLap (S.metric t) ((G.pullCov t).multilinear 2)
        (G.pulledForm t) x (vec2 v w) +
        2 * curvatureRicciContractionAt (S.metric t) x (vec2 (G.U t x v) (G.U t x w))) t := by
  rw [G.form_laplacian]
  simp_rw [G.form_eval]
  exact ricci_moving_deriv h.solution t (h.kahler t) x (h.bk t x) (G.ode t x v) (G.ode t x w)

theorem form_inequality (h : EternalKappaSolution S J κ) (t : ℝ) (x : M)
    (v : TangentSpace I x) :
    let Δ := rawBundleConnLap (S.metric t) ((G.pullCov t).multilinear 2)
      (G.pulledForm t) x (vec2 v v)
    let dt := deriv (fun s => G.pulledForm s x (vec2 v v)) t
    0 ≤ dt - Δ ∧ dt - Δ ≤ 2 * S.scalar t x * G.pulledForm t x (vec2 v v) := by
  dsimp only
  rw [(G.form_heat h t x v v).deriv, add_sub_cancel_left, G.form_eval]
  obtain ⟨h0,hub⟩ := (h.kahler t).contraction_bounds x (h.bk t x) (G.U t x v)
  rw [mul_assoc]
  exact ⟨mul_nonneg (by norm_num) h0, mul_le_mul_of_nonneg_left hub (by norm_num)⟩

end RicciGauge
end AncientKRF

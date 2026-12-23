import KRFMin.Jet

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Harnack.Minimum
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets Ancient DifferentialGeometry.Analysis.Calculus
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

open Rigidity
variable [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
  [NeZero (Module.finrank ℝ E)] {p : M}

/-- Spatial improvements at a minimizing test survive tracing. This formulation
retains the information needed to identify the derivative of the minimizer. -/
theorem Positive.gain (hp : Positive S) (h : EternalKappaSolution S J κ)
    (peak : ScalarPeak S p) (t : ℝ) (x : M) {τ : ℝ} (hτ : 0 < τ) :
    ∃ b : TF 1, up (S.metric t) b x = vector S t x ∧ Bend (S.metric t) x τ b ∧
    ∀ (f : M → ℝ) (d : ℝ), f x = 0 → ScalarJet S t x (fun _ => f) (-d) →
      (∀ᶠ y in 𝓝 x, f y ≤ 2 * ricciTensor (S.metric t) y
        (up (S.metric t) b y - vector S t y) (up (S.metric t) b y - vector S t y)) →
      d ≤ heat S t x (least S) + (2 * least S t x + heat S t x S.scalar) / τ +
        S.scalar t x / τ^2 := by
  let a := t-τ
  have ha : a < t := sub_lt_self t hτ
  have e : t-a = τ := sub_sub_cancel _ _
  obtain ⟨b,hb,k,z⟩ := origin h peak ha x (vector S t x)
  rw [e] at k
  refine ⟨b,hb,k,?_⟩
  intro f d hf jf hle
  have j := ((hp.least_jet h t x).add jf).add (origin_term h ha x)
  have q := z _ _ j (by simp only [hf,add_zero]; rfl) (by
    filter_upwards [hle] with y hy
    rw [hp.complete]
    exact add_le_add_left (add_le_add_right hy _) _) (by
    refine Eventually.of_forall fun r w => ?_
    simp only [hf,add_zero]
    exact add_le_add_left (hp.minimum r x w).1 _)
  rw [hf,add_zero,e] at q
  field_simp at q ⊢
  linarith

theorem limit_gain {d b c : ℝ} {f : ℝ → ℝ} {l : ℝ}
    (hf : Tendsto f atTop (𝓝 l))
    (h : ∀ τ : ℝ, 0 < τ → f τ ≤ d + b / τ + c / τ^2) : l ≤ d := by
  have u : Tendsto (fun τ : ℝ => τ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have t : Tendsto (fun τ : ℝ => d + b / τ + c / τ^2) atTop (𝓝 d) := by
    simp only [div_eq_mul_inv,← inv_pow]
    simpa using (tendsto_const_nhds (x := d) |>.add (u.const_mul b)).add
      ((u.pow 2).const_mul c)
  exact le_of_tendsto_of_tendsto hf t ((eventually_gt_atTop 0).mono fun τ ht => h τ ht)

theorem Positive.super (hp : Positive S) (h : EternalKappaSolution S J κ)
    (peak : ScalarPeak S p) (t : ℝ) (x : M) :
    0 ≤ heat S t x (least S) := by
  apply limit_gain (b := 2 * least S t x + heat S t x S.scalar)
    (c := S.scalar t x) (f := fun _ => 0) tendsto_const_nhds
  intro τ hτ
  obtain ⟨b,_,_,z⟩ := hp.gain h peak t x hτ
  apply z (fun _ => 0) 0 rfl (by rw [neg_zero]; exact constant S t x 0)
  refine Eventually.of_forall fun y => mul_nonneg (by norm_num) ?_
  rw [← metricRicciAt_apply_eq_ricciTensor]
  exact ricci_nonneg (h.kahler t) y (h.bk t y) _


end Harnack.Minimum
end AncientKRF

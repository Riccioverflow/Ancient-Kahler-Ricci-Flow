import KRFHeight.Distance
import KRFHeight.Translate
import KRFHeight.Compose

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

namespace Harnack.Height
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
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable [SigmaCompactSpace M] [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]

omit [I.Boundaryless] [BoundarylessManifold I M] [ConnectedSpace M] [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ E)] in
theorem curvature (S : SolutionFamily (I := I) (M := M)) (a K : ℝ)
    (hk : ∀ t x, rmNorm (S.metric t) x ≤ K) (s : ℝ) (x : M) :
    nablaKRm04NormSqIntrinsic (S.timeShift a) 0 s x ≤ K^2 := by
  have q := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hk (s+a) x) 2
  rw [Real.sq_sqrt (normSq0S_nonneg _ _ _ _)] at q
  exact q

local notation "N" => (Module.finrank ℝ E : ℝ)

def rate (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (K : ℝ) : ℝ :=
  (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt (K^2)

omit [BoundarylessManifold I M] in
theorem calabi (h : EternalKappaSolution S J κ) (o : M) (a K : ℝ)
    (hk : ∀ t x, rmNorm (S.metric t) x ≤ K)
    {s T : ℝ} (h0 : 0 < s) (h1 : s < T) (x : M)
    (hx : 1 ≤ scaled S o a (rate E K) (s+a) x) :
    let Λ := rate E K
    let D := Real.exp (Λ*T)
    ∃ φ, Raw S (scaled S o a Λ) D (distanceCost N Λ D) (s+a) x φ := by
  let Λ := rate E K
  let D := Real.exp (Λ*T)
  have ht := h0.trans h1
  have hu : 1 ≤ Real.exp (Λ*s) * radius S o (s+a) x := by
    simpa only [scaled,add_sub_cancel_right] using hx
  have hox : o ≠ x := by
    intro e
    subst x
    simp [radius,riemannianEDistOf_self] at hu
    exact one_pos.not_ge hu
  have hc : RiemannianMetricComplete ((S.timeShift a).metric 0) := by
    rw [SolutionFamily.timeShift_metric,zero_add]
    exact h.complete _
  obtain ⟨f,hf,hn,hd,hg,hg',hs,hl⟩ :=
    exists_scaled_distance_calabi_upper_support_of_solution (S.timeShift a)
      (isSolutionOn_timeShift h.solution a) o ht (fun _ _ => Set.mem_univ _)
      (fun _ _ => Set.mem_univ _) hc (sq_nonneg K) (fun r _ y => curvature S a K hk r y)
      ⟨h0.le,h1.le⟩ h0 x (riemannianEDistOf_ne_top _ _ _) hox
  have hsup := split_support (u := scaled S o a Λ) (a := a) (x := x)
    (f := f) h0 h1 (by
      filter_upwards [hn] with q hq
      rw [scaled,add_sub_cancel_right]
      exact hq)
  have j := shift_jet S a h0 h1 x f hd ⟨hg,hg'⟩
  have hl0 : 0 ≤ Λ := by unfold Λ rate; positivity
  have he : Real.exp (Λ*s) ≤ D :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1.le hl0)
  refine ⟨back a f,?_,hsup.1,hsup.2,⟨j.reg,j.eqn.1,rfl⟩,?_,?_⟩
  · rw [back,scaled,add_sub_cancel_right]
    exact hf
  · rw [back,add_sub_cancel_right]
    have hh : Real.exp (2*Λ*s) ≤ D^2 := by
      rw [show 2*Λ*s = Λ*s + Λ*s by ring,Real.exp_add,← sq]
      exact pow_le_pow_left₀ (Real.exp_pos _).le he 2
    exact hs.trans hh
  · rw [j.eqn.2]
    exact (distance_bound (Λ := Λ) (n := N) (by positivity) (Real.exp_pos _) he hu).trans hl

end Harnack.Height
end AncientKRF

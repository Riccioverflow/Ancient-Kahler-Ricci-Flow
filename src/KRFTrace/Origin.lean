import KRFTrace.Compare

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

namespace Harnack.Rigidity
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
open Set Filter Jets DifferentialGeometry.Analysis.Calculus
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

open Data Ancient
variable [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
  [NeZero (Module.finrank ℝ E)] {p : M}
local notation "Idx" => Fin (Module.finrank ℝ E)

/- Trace comparison at the chosen second vector. The single B produced here
has a prescribed covariant derivative, also used in the rigidity argument. -/
set_option maxHeartbeats 700000 in
theorem origin (h : EternalKappaSolution S J κ) (hp : ScalarPeak S p)
    {a t : ℝ} (ha : a < t) (x : M) (v : TangentSpace I x) :
    ∃ b : TF 1, up (S.metric t) b x = v ∧ Bend (S.metric t) x (t-a) b ∧
    ∀ (f : ℝ → M → ℝ) (m : ℝ), ScalarJet S t x f m →
      f t x = traceValue S t x v + S.scalar t x / (t-a) →
      (∀ᶠ y in 𝓝 x, f t y ≤ traceValue S t y (up (S.metric t) b y) + S.scalar t y / (t-a)) →
      (∀ᶠ r in 𝓝[<] t, ∀ w, f r x ≤ traceValue S r x w + S.scalar r x / (r-a)) →
      -(2 * (1/(t-a)) * f t x) ≤ m := by
  obtain ⟨e,l,he,hl,hn,_⟩ := (h.kahler t).ricci_eigenframe x (h.bk t x)
  obtain ⟨A,C,B,k,hr⟩ := common (h.kahler t) x t (t-a) v e
  have bv := up_unique _ _ _ v (k 0).right
  refine ⟨B t,bv,(k 0).bend,?_⟩
  intro f m hf heq hy ht
  obtain ⟨R,hR,r⟩ := mixed_jet h ha x e he k hr
  have n : 0 ≤ ∑ i, R i i := by
    simp only [r]
    exact nonneg_trace h.solution (clock a t) (Set.mem_univ _) (h.kahler t) x e l
      he hl hn v (fun w => Height.finite h hp ha x w v)
  refine (gram_jet h e he k).lower hR n hf ?_ ?_ ?_
  · rw [heq,← trace_shift S ha,← trace_pair S (clock a t) h.solution (Set.mem_univ _)
      (h.kahler t) x e he]
    apply Finset.sum_congr rfl
    intro i _
    rw [mixedVal,ite_eq_left rfl,zval_eq h ha (hr i),bv,up_unique _ _ _ (e i) (k i).left]
  · filter_upwards [hy] with y hu
    intro hc
    exact (mul_le_mul_of_nonneg_left hu hc.le).trans (polynomial_ge h hp ha hr B y)
  · filter_upwards [ht,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)] with s hu hs
    intro hc
    exact (mul_le_mul_of_nonneg_left (hu _) hc.le).trans
      (polynomial_ge h hp (show a < s from hs) hr B x)


end Harnack.Rigidity
end AncientKRF

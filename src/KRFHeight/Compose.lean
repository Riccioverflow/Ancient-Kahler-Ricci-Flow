import KRFHeight.Profile
import KRFHeight.Powers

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

variable {R φ : ℝ → M → ℝ} {t A D : ℝ} {x : M}

/-- A parabolic upper support with control of the gradient and heat operator.
It is only needed where the scaled distance is at least one. -/
structure Raw (S : SolutionFamily (I := I) (M := M)) (R : ℝ → M → ℝ)
    (D A t : ℝ) (x : M) (φ : ℝ → M → ℝ) : Prop where
  eq : φ t x = R t x
  spatial : ∀ᶠ y in 𝓝 x, R t y ≤ φ t y
  past : ∀ᶠ s in 𝓝[<] t, R s x ≤ φ s x
  jet : ScalarJet S t x φ (heat S t x φ)
  slope : slopeSq (S.metric t) (φ t) x ≤ D^2
  lower : -A ≤ heat S t x φ

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem high_support (ha : 0 ≤ A) (hr : 1 ≤ R t x) (h : Raw S R D A t x φ) :
    Support S (fun s y => profile (R s y)) (cost D A) t x
      (fun s y => 1 + (φ s y - 1)^4) := by
  have k := quartic h.jet
  refine ⟨?_,h.spatial.mono (fun _ hy => dominates hy),h.past.mono (fun _ hy => dominates hy),
    ⟨k.reg,k.eqn.1,rfl⟩,?_⟩
  · rw [h.eq,high hr]
  · rw [k.eqn.2]
    have h1 := profile_lower ha (hr.trans_eq h.eq.symm) h.lower h.slope
    rw [h.eq] at h1
    rw [h.eq]
    exact h1

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem low_support (S : SolutionFamily (I := I) (M := M)) (D : ℝ) (ha : 0 ≤ A)
    (hr : R t x < 1) (hc : ContinuousAt (fun p : ℝ × M => R p.1 p.2) (t,x)) :
    Support S (fun s y => profile (R s y)) (cost D A) t x (fun _ _ => 1) := by
  have j := constant S x t 1
  have hn := hc.eventually (gt_mem_nhds hr)
  have c : ContinuousAt (fun y : M => (t,y)) x :=
    (continuous_const.prodMk continuous_id).continuousAt
  have d : ContinuousAt (fun s : ℝ => (s,x)) t :=
    (continuous_id.prodMk continuous_const).continuousAt
  refine ⟨(flat hr.le).symm,?_,?_,⟨j.reg,j.eqn.1,rfl⟩,?_⟩
  · filter_upwards [c.eventually hn] with y hy
    exact (flat (show R t y < 1 from hy).le).le
  · filter_upwards [d.continuousWithinAt.tendsto.eventually hn] with r hy
    exact (flat (show R r x < 1 from hy).le).le
  · rw [j.eqn.2]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (cost_nn D ha))
      (zero_le_one.trans (one_le _))

end Harnack.Height
end AncientKRF

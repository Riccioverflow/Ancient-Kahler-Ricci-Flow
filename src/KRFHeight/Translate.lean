import Mathlib.Analysis.Calculus.Deriv.Shift
import KRFHeight.Powers
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.CalabiSupport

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

def back (a : ℝ) (f : ℝ → M → ℝ) (t : ℝ) := f (t-a)

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem shift_jet (S : SolutionFamily (I := I) (M := M)) (a : ℝ)
    {s T : ℝ} (h0 : 0 < s) (h1 : s < T) (x : M) (f : ℝ → M → ℝ)
    (ht : DifferentiableWithinAt ℝ (fun r => f r x) (Icc 0 T) s)
    (hf : Regular ((S.timeShift a).metric s) x (f s)) :
    ScalarJet S (s+a) x (back a f)
      (parabolicOperatorWithDrift (flowG (S.timeShift a)) T (fun _ y => (0 : TangentSpace I y))
        f s x) := by
  have hn := Icc_mem_nhds h0 h1
  have hd := (ht.differentiableAt hn).hasDerivAt
  have hv : HasDerivAt (fun r => f (r-a) x) (deriv (fun r => f r x) s) (s+a) := by
    have m : HasDerivAt (fun r => f r x) (deriv (fun r => f r x) s) ((s+a)-a) := by
      rwa [add_sub_cancel_right]
    exact m.comp_sub_const (s+a) a
  refine ⟨?_,hv.differentiableAt.hasDerivAt,?_⟩
  · rw [back,add_sub_cancel_right]
    exact hf
  · rw [heat,parabolicOperatorWithDrift,Family.heatOperatorWithDrift_zero_drift,
      derivWithin_of_mem_nhds hn]
    unfold back
    rw [hv.deriv,add_sub_cancel_right]
    rfl

theorem split_support {X : Type*} [TopologicalSpace X] {a s T : ℝ} {x : X}
    (h0 : 0 < s) (h1 : s < T) {u f : ℝ → X → ℝ}
    (h : ∀ᶠ p in 𝓝[spacetimeSlab (M := X) T] (s,x), u (p.1+a) p.2 ≤ f p.1 p.2) :
    (∀ᶠ y in 𝓝 x, u (s+a) y ≤ back a f (s+a) y) ∧
    ∀ᶠ t in 𝓝[<] (s+a), u t x ≤ back a f t x := by
  have hn : spacetimeSlab (M := X) T ∈ 𝓝 (s,x) :=
    prod_mem_nhds (Icc_mem_nhds h0 h1) univ_mem
  rw [nhdsWithin_eq_nhds.mpr hn] at h
  constructor
  · have c : ContinuousAt (fun y : X => (s,y)) x :=
      (continuous_const.prodMk continuous_id).continuousAt
    simp only [back,add_sub_cancel_right]
    exact c.eventually h
  · have c : Tendsto (fun t : ℝ => (t-a,x)) (𝓝[<] (s+a)) (𝓝 (s,x)) := by
      have k : ContinuousAt (fun t : ℝ => (t-a,x)) (s+a) := by fun_prop
      simpa using k.continuousWithinAt (s := Iio (s+a)).tendsto
    filter_upwards [c.eventually h] with t ht
    simpa only [back,sub_add_cancel] using ht

end Harnack.Height
end AncientKRF

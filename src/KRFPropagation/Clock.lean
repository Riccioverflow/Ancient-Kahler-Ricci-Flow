import KRFPropagation.Polynomial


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

namespace Propagation
open Harnack Harnack.Height Harnack.Jets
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

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 950000

def clock (s : ℝ) := Real.sqrt (1-s)

theorem clock_ge {s : ℝ} (h : s ≤ 0) : 1 ≤ clock s := by
  simpa [clock] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1-s by linarith)

theorem clock_pos {s : ℝ} (h : s ≤ 0) : 0 < clock s :=
  zero_lt_one.trans_le (clock_ge h)

theorem clock_sq {s : ℝ} (h : s ≤ 0) : clock s ^ 2 = 1-s :=
  Real.sq_sqrt (by linarith)

theorem clock_anti : Antitone clock := fun _ _ h => Real.sqrt_le_sqrt (by linarith)

theorem clock_cont : Continuous clock := by unfold clock; fun_prop

theorem clock_deriv (ht : t ≤ 0) (L B : ℝ) :
    HasDerivAt (fun s => L * clock s + 2*B) (-(L/2) / clock t) t := by
  have h := (((hasDerivAt_id' t).const_sub (1:ℝ)).sqrt (by linarith)).const_mul L
  convert h.add_const (2*B) using 1
  · rfl
  unfold clock
  ring

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem shift (j : ScalarJet S t x f r) {l : ℝ → ℝ} {b : ℝ} (d : HasDerivAt l b t) :
    ScalarJet S t x (fun s y => l s + f s y) (b+r) ∧
    slopeSq (S.metric t) (fun y => l t + f t y) x = slopeSq (S.metric t) (f t) x := by
  have hc : ScalarJet S t x (fun s _ => l s) b := by
    refine ⟨regular_of_smooth _ _ contMDiff_const,d.differentiableAt.hasDerivAt,?_⟩
    change deriv l t - laplacian (metricCov (S.metric t)) (S.metric t) (fun _ => l t) x = b
    rw [d.deriv,laplacian_const,sub_zero]
  refine ⟨hc.add j,?_⟩
  simp only [slopeSq,gradientFun_add _ hc.reg.first.self_of_nhds j.reg.first.self_of_nhds,
    gradientFun_const,zero_add]

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem quartic_slope (j : ScalarJet S t x f r) :
    slopeSq (S.metric t) (fun y => 1 + (f t y - 1)^4) x =
      16 * ((f t x - 1)^3)^2 * slopeSq (S.metric t) (f t) x := by
  obtain ⟨k,h⟩ := offset j
  have b := (shift (square (square k)) (hasDerivAt_const t 1)).2
  rw [square_slope (square k).reg,square_slope k.reg,h] at b
  rw [show (fun y => 1 + (f t y - 1)^4) = (fun y => 1 + ((f t y - 1)^2)^2) by
    funext; ring, b]
  ring

end Propagation
end AncientKRF

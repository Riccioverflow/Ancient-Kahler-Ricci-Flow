import KRFRank.TransverseSpeed
import KRFRank.PlaneExp
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Constancy of each block of the metric pulled back by the exponential -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities Sectional

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}

open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation
variable [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {hn : IsMetricNorm (I := I) g}

def expInner (g : SmoothRiemannianMetric I M) (hn : IsMetricNorm (I := I) g)
    (p : M) (u a b : E) : ℝ :=
  let F := fun a : E => expMapIntrinsic g hn p a
  g.inner (F u) (mfderiv 𝓘(ℝ,E) I F u a) (mfderiv 𝓘(ℝ,E) I F u b)

namespace TangentReflection
variable (D : TangentReflection g) {p : M} {a b : E} {c d : ℝ}

omit [CompleteSpace E] [BoundarylessManifold I M] in
theorem exp_line (h : D.Parallel) (hn : IsMetricNorm (I := I) g) (u : E)
    (ha : D.reflect p a = c • a) :
    let F := fun s : ℝ => expMapIntrinsic g hn p (u+s • a)
    D.reflect (F 0) (mfderiv Iᵣ I F 0 (1:ℝ)) = c • mfderiv Iᵣ I F 0 (1:ℝ) := by
  let F := fun s : ℝ => expMapIntrinsic g hn p (u+s • a)
  have he : (mfderiv Iᵣ I F 0 (1:ℝ) : E) =
      mfderiv 𝓘(ℝ,E) I (fun z : E => expMapIntrinsic g hn p z) u a :=
    Variation.intrinsic_jacobi_one g hn p u a
  let L := fun y => (D.reflect y : E →L[ℝ] E)
  change L (F 0) (mfderiv Iᵣ I F 0 (1:ℝ)) = c • (mfderiv Iᵣ I F 0 (1:ℝ) : E)
  have h₀ : F 0 = expMapIntrinsic g hn p u := by simp [F]
  rw [he,h₀]
  have hh := D.exp_commutes h hn p u a
  rw [ha,map_smul] at hh
  exact hh.symm

omit [CompleteSpace E] [BoundarylessManifold I M] in
theorem exp_length_deriv (h : D.Parallel) (hn : IsMetricNorm (I := I) g) (u : E)
    (hc : c*d = -1) (ha : D.reflect p a = d • a) (hb : D.reflect p b = c • b) :
    HasDerivAt (fun t : ℝ => expInner g hn p (u+t • b) a a) 0 0 := by
  let F := fun z : E => expMapIntrinsic g hn p z
  let f := fun s t : ℝ => F (u+t • b+s • a)
  have hf : ContMDiff (𝓘(ℝ,ℝ).prod Iᵣ) I ∞ (fun z : ℝ × ℝ => f z.1 z.2) :=
    (Intrinsic.intrinsicFiber_smooth g hn p).comp
      ((contMDiff_const.add (contMDiff_snd.smul contMDiff_const)).add
        (contMDiff_fst.smul contMDiff_const))
  have hV (s) : D.reflect (f s 0) (mfderiv Iᵣ I (f s) 0 (1:ℝ)) =
      c • mfderiv Iᵣ I (f s) 0 (1:ℝ) := by
    have he : f s = (fun t : ℝ => F (u+s • a+t • b)) := by
      funext t
      simp only [f,add_right_comm u (t • b)]
    rw [he]
    exact D.exp_line h hn _ hb
  have hU : D.reflect (f 0 0) (mfderiv Iᵣ I (fun s => f s 0) 0 (1:ℝ)) =
      d • mfderiv Iᵣ I (fun s => f s 0) 0 (1:ℝ) := D.exp_line h hn _ ha
  have hh := D.transverse_speed h hf hc hV hU
  apply hh.congr_of_eventuallyEq
  filter_upwards with t
  have he : (mfderiv Iᵣ I (fun s => f s t) 0 (1:ℝ) : E) =
      mfderiv 𝓘(ℝ,E) I F (u+t • b) a := Variation.intrinsic_jacobi_one g hn p _ _
  have h₀ : f 0 t = F (u+t • b) := by simp [f]
  let R := fun y (z : E) => g.inner y z z
  exact (congrArg₂ R h₀ he).symm

omit [CompleteSpace E] [BoundarylessManifold I M] in
theorem exp_length (h : D.Parallel) (hn : IsMetricNorm (I := I) g) (u : E)
    (hc : c*d = -1) (ha : D.reflect p a = d • a) (hb : D.reflect p b = c • b) :
    expInner g hn p (u+b) a a = expInner g hn p u a a := by
  let F := fun t : ℝ => expInner g hn p (u+t • b) a a
  have hd (r : ℝ) : HasDerivAt F 0 r := by
    have hh : HasDerivAt (fun t : ℝ => expInner g hn p (u+r • b+t • b) a a) 0 (r-r) := by
      rw [sub_self]
      exact D.exp_length_deriv h hn _ hc ha hb
    apply (HasDerivAt.comp_sub_const r r hh).congr_of_eventuallyEq
    filter_upwards with t
    simp only [F,sub_smul,add_assoc,add_sub_cancel]
  simpa [F] using is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) 1 0

end TangentReflection
end AncientKRF.TwoPlanes
end

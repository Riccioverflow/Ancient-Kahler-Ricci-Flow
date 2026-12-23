import KRFRank.BarrierPower
import KRFPropagation.Support
import KRFPropagation.Slab

/-! # Choice of distance and time weights for a decaying supersolution -/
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

namespace ParabolicComparison
open Harnack hiding clock
open Harnack.Height Harnack.Jets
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

set_option maxHeartbeats 2000000

set_option backward.isDefEq.respectTransparency false

open Propagation

variable {K D P ε : ℝ} {m : ℕ}


structure Parameters (K P : ℝ) (m : ℕ) (D ε : ℝ) : Prop where
  cap : K^2 ≤ 2^m * (1/2:ℝ)
  large : 1 ≤ D
  drift : 4*P ≤ D
  pos : 0 < ε
  slope : 16 ≤ ε * D^2
  loss : 4^m * ε ≤ 1/8

theorem parameters (K P : ℝ) (hp : 0 ≤ P) :
    ∃ (m : ℕ) (D ε : ℝ), Parameters K P m D ε := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (2*K^2) (by norm_num : (1:ℝ) < 2)
  let D := 1 + 4*P + 128*4^m
  have hd : 1 ≤ D := by unfold D; linarith [show 0 < (4:ℝ)^m by positivity]
  have he : 4*P ≤ D := by unfold D; linarith [show 0 < (4:ℝ)^m by positivity]
  refine ⟨m,D,(8*4^m)⁻¹,?_⟩
  constructor
  · linarith
  · exact hd
  · exact he
  · positivity
  · rw [le_inv_mul_iff₀ (by positivity : (0:ℝ) < 8*4^m)]
    have : 128*4^m ≤ D := by unfold D; linarith
    nlinarith
  · apply le_of_eq
    field_simp

theorem Parameters.positive (h : Parameters K P m D ε) : 0 < D :=
  zero_lt_one.trans_le h.large

def ratio (D : ℝ) (d : ℝ → M → ℝ) (s : ℝ) (y : M) := (D*clock s)⁻¹ * d s y

def barrier (m : ℕ) (D : ℝ) (d : ℝ → M → ℝ) (s : ℝ) (y : M) :=
  (clock s ^ 3)⁻¹ * (profile (ratio D d s y))^(2^m:ℕ)

theorem clock_inv_scale (ht : t ≤ 0) (hd : 0 < D) :
    HasDerivAt (fun s => (D * clock s)⁻¹) ((D * clock t)⁻¹ / (2 * clock t ^ 2)) t := by
  have h : HasDerivAt (fun s => D * clock s) (-(D/2)/clock t) t := by
    simpa using clock_deriv ht D 0
  have hc := clock_pos ht
  convert h.inv (mul_pos hd hc).ne' using 1
  field_simp

theorem clock_cube (ht : t ≤ 0) :
    HasDerivAt (fun s => (clock s ^ 3)⁻¹) ((3/2:ℝ) * (clock t ^ 3)⁻¹ / clock t ^ 2) t := by
  have h : HasDerivAt clock (-(1/2)/clock t) t := by simpa using clock_deriv ht 1 0
  have hc := clock_pos ht
  convert (h.pow 3).inv (pow_ne_zero _ hc.ne') using 1
  norm_num
  field_simp

end ParabolicComparison
end AncientKRF
end

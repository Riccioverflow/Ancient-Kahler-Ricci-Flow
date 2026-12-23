import FullKRF.RealDetect
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Estimates.Shi.Derivatives.Local

/-! # A Type-I scalar gradient estimate with the time shift retained -/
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
  {g : SmoothRiemannianMetric I M}

namespace ScalarSpread
open RealPropagation
open Propagation
open Harnack hiding clock penalty
open Harnack.Height Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 1100000
variable [SigmaCompactSpace M] {F : AncientFlow I M} {K a b L B T : ℝ}

variable {q w P Z A c : ℝ} {N : ℕ}

open DifferentialGeometry.RicciFlow.Noncollapsing (FlowMetricBall)
open scoped ENNReal

omit [BoundarylessManifold I M] in
theorem gradient (hi : F.IsTypeI) :
    ∃ L > (0:ℝ), ∀ t < 0, ∀ x (v : TangentSpace I x),
      |(F.S.metric t).inner x (gradientFun (F.S.metric t) (F.S.scalar t) x) v| ≤
        (L / (clock t)^3) * Real.sqrt ((F.S.metric t).inner x v v) := by
  obtain ⟨θ,A,hθ,_,hA,hg⟩ :=
    Noncollapsing.FlowMetricBall.scalar_gradient_estimate (E := E) (I := I) (M := M)
  obtain ⟨K,hK,k⟩ := hi
  let δ := (Real.sqrt K)⁻¹
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨A/δ^3,by positivity,fun t ht x v => ?_⟩
  let ρ := δ * clock t
  have hp := clock_pos ht.le
  have hr : 0 < ρ := mul_pos hd hp
  let time : (RealTimeInterval.infiniteClosed 0 0 le_rfl).FlowTime :=
    ⟨t,ht.le⟩
  let B : FlowMetricBall F.S time := ⟨x,ρ,hr⟩
  have hb : B.IsRmControlled := by
    refine ⟨fun _ hs => le_trans hs.2 ht.le,?_⟩
    intro s hs y _
    have hs' : s ≤ t := hs.2
    have hs₀ := hs'.trans ht.le
    have hu := k s hs₀ y
    rw [abs_of_nonpos hs₀,← sub_eq_add_neg] at hu
    have hh := hu.trans (div_le_div_of_nonneg_left hK.le
      (by linarith : 0 < 1-t) (by linarith))
    have hm := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
    rw [Real.sq_sqrt (normSq0S_nonneg _ _ _ _)] at hm
    change ρ^4 * normSq0S (F.S.metric s) y 4 (F.S.rm04 s y) ≤ 1
    refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ ρ^4)).trans_eq ?_
    rw [show ρ^4 = (ρ^2)^2 by ring]
    unfold ρ δ
    rw [mul_pow,inv_pow,Real.sq_sqrt hK.le,clock_sq ht.le]
    have ht' : 0 < 1-t := by linarith
    field_simp
  have htB : t ∈ Icc ((time : ℝ) - θ * B.radius ^ 2 / 2) (time : ℝ) :=
    ⟨sub_le_self _ (by positivity),le_rfl⟩
  have hx : riemannianEDistOf (F.S.metric t) B.center x < ENNReal.ofReal (B.radius / 8) := by
    change riemannianEDistOf (F.S.metric t) x x < ENNReal.ofReal (ρ/8)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  rw [show A / δ^3 / clock t^3 = A / ρ^3 by unfold ρ; field_simp]
  exact hg F.onPast B hb (fun _ hs => lt_of_le_of_lt hs.2 ht)
    (fun s hs => F.complete s (le_trans hs.2 ht.le)) t htB x v hx

end ScalarSpread
end AncientKRF
end

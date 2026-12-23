import KRFRank.BarrierMaximum

/-! # Vanishing in the distant past under local asymptotic scalar control -/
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

variable [SigmaCompactSpace M] [ConnectedSpace M] {F : AncientFlow I M} {o : M}

variable [NeZero (Module.finrank ℝ E)] {a b η : ℝ} {Q : ℝ → M → ℝ}


theorem liouville (h : F.KappaSolution J κ) (k : Cap F K) (o : M)
    (hr : ∀ A > (0:ℝ), ∀ᶠ T : ℝ in atTop, ∀ y,
      radius F.S o (-T) y ≤ A * Real.sqrt T → |T * F.S.scalar (-T) y - 1| < 1/16)
    (hq : ∀ s < 0, ∀ y, Q s y ≤ (F.S.scalar s y)^2)
    (hc : ∀ s < 0, ∀ y, ContinuousAt (fun p : ℝ × M => Q p.1 p.2) (s,y))
    (hj : ∀ s < 0, ∀ y, ScalarJet F.S s y Q (F.S.scalar s y * Q s y)) :
    ∃ b < (0:ℝ), ∀ t ≤ b, ∀ x, Q t x ≤ 0 := by
  obtain ⟨m,D,ε,p⟩ := parameters K _ (penalty_nn (Module.finrank ℝ E) K)
  have hd := p.positive
  obtain ⟨L,hL⟩ := eventually_atTop.1 (hr (4*D) (by positivity))
  let b := -(max L 16)
  have hb : b < 0 := by unfold b; linarith [le_max_right L (16:ℝ)]
  have aux (s) (hs : s ≤ b) (y : M) :
      clock s^2 * F.S.scalar s y ≤ 5/4 + 2^m * rate (ratio D (radius F.S o) s y) := by
    have ht := hs.trans hb.le
    have hp := clock_pos ht
    unfold rate
    split
    · have hk := (le_div_iff₀ (by positivity : 0 < clock s^2)).mp (k s ht y)
      linarith only [hk,p.cap]
    · rename_i hh
      have hu := lt_of_not_ge hh
      rw [ratio,inv_mul_eq_div,div_lt_iff₀ (mul_pos hd hp)] at hu
      have h₁ : L ≤ -s := by unfold b at hs; linarith [le_max_left L (16:ℝ)]
      have h₂ : 16 ≤ -s := by unfold b at hs; linarith [le_max_right L (16:ℝ)]
      have hv : clock s ≤ 2*Real.sqrt (-s) := by
        nlinarith [clock_sq ht,Real.sq_sqrt (neg_nonneg.mpr ht),Real.sqrt_nonneg (-s)]
      have hw : radius F.S o s y ≤ 4*D * Real.sqrt (-s) := by
        linarith only [hu,mul_le_mul_of_nonneg_left hv hd.le]
      have ht' := hL (-s) h₁ y
      rw [neg_neg] at ht'
      have hz := (abs_lt.mp (ht' hw)).2
      rw [clock_sq ht]
      linarith only [hz,mul_le_mul_of_nonneg_right h₂ (h.curvature ht y).1]
  refine ⟨b,hb,fun t ht x => ?_⟩
  by_contra! hpos
  have ht' := ht.trans_lt hb
  let B := barrier m D (radius F.S o) t x
  have hB : 0 < B := mul_pos (inv_pos.mpr (pow_pos (clock_pos ht'.le) _))
    (pow_pos (zero_lt_one.trans_le (one_le _)) _)
  have hl : Q t x < (Q t x / B) * B :=
    dominated h k p o ht' (fun s hs => aux s (hs.trans ht)) hq hc hj (div_pos hpos hB) x
  exact hl.ne (div_mul_cancel₀ _ hB.ne').symm

end ParabolicComparison
end AncientKRF
end

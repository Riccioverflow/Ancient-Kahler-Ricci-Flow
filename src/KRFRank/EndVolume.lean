import KRFRank.EndBound

/-! # Volume of one-sided neighborhoods of the extremal critical sets -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Intrinsic
open DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp

namespace AncientKRF.Soliton
open EntropyRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {g : SmoothRiemannianMetric I M} {τ : ℝ}

attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
local notation "Smooth" => ContMDiff I 𝓘(ℝ,ℝ) ∞

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


variable {f : C^∞⟮I, M; ℝ⟯}
local notation "dimR" => (Module.finrank ℝ E : ℝ)



variable {σ a ε r : ℝ} {d : ℕ}


theorem EndEstimate.volume (h : EndEstimate g f σ a r d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      (μg g).real {x | σ * (f x - a) ≤ ε} ≤ C * ε^d := by
  obtain ⟨C,hC⟩ := h.last
  refine ⟨2^(d+1) * |C|,by positivity,fun ε hε => ?_⟩
  let S := {x | σ * (f x - a) ≤ ε}
  have hs : MeasurableSet S :=
    (isClosed_le (continuous_const.mul (f.contMDiff.continuous.sub continuous_const))
      continuous_const).measurableSet
  have hi : Integrable (S.indicator 1 : M → ℝ) (μg g) :=
    (int_of_cont g (continuous_const (y := (1:ℝ)))).indicator hs
  have hj := (h.integrable hε (d+1)).const_mul ((2*ε)^(d+1))
  have hl := integral_mono hi hj (fun x => by
    have hx : 0 < endPole σ a ε f x := inv_pos.mpr (h.den hε x)
    by_cases hm : x ∈ S
    · rw [Set.indicator_of_mem hm,Pi.one_apply,← mul_pow]
      apply one_le_pow₀
      unfold endPole
      rw [← div_eq_mul_inv,one_le_div (h.den hε x)]
      change σ * (f x - a) ≤ ε at hm
      linarith only [hm]
    rw [Set.indicator_of_notMem hm]
    positivity)
  rw [integral_indicator_one hs,integral_const_mul] at hl
  refine hl.trans ?_
  calc
    _ = 2^(d+1)*ε^d * (ε * endMoment g f σ a ε (d+1)) := by
      unfold endMoment
      rw [mul_pow,pow_succ ε]
      ring
    _ ≤ 2^(d+1)*ε^d * |C| :=
      mul_le_mul_of_nonneg_left ((hC ε hε).trans (le_abs_self _)) (by positivity)
    _ = _ := by ring

end AncientKRF.Soliton
end

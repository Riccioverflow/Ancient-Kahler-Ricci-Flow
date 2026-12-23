import KRFRank.StrictEndMoment

/-! # A difference of inverse moments detects thin endpoint neighborhoods -/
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



def endDiff (d : ℕ) : ℝ := (1/2:ℝ)^d - (1/4:ℝ)^d

theorem endDiff_pos (hd : 0 < d) : 0 < endDiff d :=
  sub_pos.mpr (pow_lt_pow_left₀ (by norm_num) (by norm_num) hd.ne')

theorem pole_difference {x t : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) (ht : ε ≤ t/4)
    (h : x ≤ ε) (d : ℕ) :
    endDiff d ≤ ε^d * (((x + ε)⁻¹)^d - ((x + t)⁻¹)^d) := by
  have hp : 0 < x + ε := by positivity
  have hq : 0 < x + t := by linarith only [hx,hε,ht]
  rw [endDiff,mul_sub,← mul_pow,← mul_pow,← div_eq_mul_inv,← div_eq_mul_inv]
  refine sub_le_sub (pow_le_pow_left₀ (by norm_num) ((le_div_iff₀ hp).mpr ?_) _)
    (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hq).mpr ?_) _)
  · linarith only [h]
  linarith only [ht,hx]

theorem EndEstimate.difference (h : EndEstimate g f σ a r d)
    {t : ℝ} (hε : 0 < ε) (ht : ε ≤ t/4) :
    (μg g).real {x | σ * (f x - a) ≤ ε} * endDiff d ≤
      ε^d * (endMoment g f σ a ε d - endMoment g f σ a t d) := by
  have ht' : 0 < t := by linarith only [hε,ht]
  let S := {x | σ * (f x - a) ≤ ε}
  have hs : MeasurableSet S :=
    (isClosed_le (continuous_const.mul (f.contMDiff.continuous.sub continuous_const))
      continuous_const).measurableSet
  have hi : Integrable (S.indicator (fun _ => endDiff d) : M → ℝ) (μg g) :=
    (int_of_cont g (continuous_const (y := endDiff d))).indicator hs
  have he := h.integrable hε d
  have hf := h.integrable ht' d
  have hj := (he.sub hf).const_mul (ε^d)
  have hl := integral_mono hi hj (fun x => by
    by_cases hm : x ∈ S
    · rw [Set.indicator_of_mem hm]
      exact pole_difference (h.range x) hε ht hm d
    rw [Set.indicator_of_notMem hm]
    apply mul_nonneg (pow_nonneg hε.le _)
    apply sub_nonneg.mpr
    exact pow_le_pow_left₀ (inv_pos.mpr (h.den ht' x)).le
      ((inv_le_inv₀ (h.den ht' x) (h.den hε x)).mpr
        (add_le_add_right (by linarith only [ht,hε]) _)) d)
  simp only [Pi.sub_apply] at hl
  rw [integral_indicator_const _ hs,smul_eq_mul,integral_const_mul,integral_sub he hf] at hl
  exact hl

end AncientKRF.Soliton
end

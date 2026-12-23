import KRFRadius.Normal
import KRFExperiment.TraceBound

/-! # Uniform normal balls from bounded curvature and slice noncollapsing -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius
open DifferentialGeometry.Geometry.Comparison.Volume.Bishop
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

namespace AncientKRF
namespace Radius
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M} {κ D s K : ℝ}

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup TensorField.tangentSpaceNormedSpace
attribute [local instance] measurableE borelE
local notation "N" => Module.finrank ℝ E
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [CompleteSpace E] [T2Space (TangentBundle I M)] [ConnectedSpace M]

theorem small_radius (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] (hs : 0 < s) (hk : 0 < κ) :
    ∃ D : ℝ, 0 < D ∧ D < s ∧ Ratio E D κ s := by
  let A := (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ
  let B := (volume : Measure E).toSphere univ
  let C := A * ENNReal.ofReal (hyperbolicRadialVolume 0 ((Module.finrank ℝ E)-1) s) +
           B * ENNReal.ofReal (hyperbolicRadialVolume 0 ((Module.finrank ℝ E)-1) (s+s))
  have ha : A ≠ ⊤ := measure_ne_top _ _
  have hb : B ≠ ⊤ := measure_ne_top _ _
  have hc : C ≠ ⊤ := by
    unfold C
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ha ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top hb ENNReal.ofReal_ne_top⟩
  let L := ENNReal.ofReal (s/2) * (ENNReal.ofReal κ * ENNReal.ofReal s ^ (Module.finrank ℝ E)) / C
  have hl : 0 < L := ENNReal.div_pos (by positivity) hc
  obtain ⟨r,hr,hlr⟩ := exists_between (lt_min (ENNReal.ofReal_pos.mpr hs) hl)
  have h₁ := hlr.trans_le (min_le_left _ _)
  have h₂ := hlr.trans_le (min_le_right _ _)
  have hf := (h₁.trans ENNReal.ofReal_lt_top).ne
  exact ⟨r.toReal,ENNReal.toReal_pos hr.ne' hf,ENNReal.toReal_lt_of_lt_ofReal h₁,
    by unfold Ratio; rw [ENNReal.ofReal_toReal hf]; exact h₂⟩

variable [BoundarylessManifold I M]

theorem uniform_framed_balls (hE : IsMetricNorm (I := I) g) (hk : IsKahler g J)
    (hb : ∀ y, BKAt g J y) (hn : SliceNoncollapsed g κ)
    (hK : 0 < K) (hB : ∀ y, rmNorm g y ≤ K) :
    ∃ D : ℝ, 0 < D ∧ ∀ p, Nonempty (IntrinsicBallChart g hE p D) := by
  let L := (N:ℝ)^2 * K + 1
  have hL : 0 < L := by unfold L; positivity
  have hρ : 0 < min (1 / Real.sqrt L) (Real.pi / Real.sqrt K) := by positivity
  obtain ⟨R,hR,hr,herr⟩ := Jacobi.exists_uniform_intrinsicFrame_gronwall_scale N hρ hK.le
  let s := R/8
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨D,hd,hds,ratio⟩ := small_radius E hs hn.1
  have hpi : 8*s ≤ Real.pi / Real.sqrt K := by
    unfold s; linarith [hr.trans (min_le_right _ _)]
  have hRm (p : M) : ∀ y, riemannianEDist I p y < ENNReal.ofReal (8*s) → rmNorm g y ≤ K :=
    fun y _ => hB y
  have he : Small N s K := fun a ha h => herr a ha (by unfold s at h; linarith)
  have h₁ : s ≤ 1 / Real.sqrt L := by unfold s; linarith [hr.trans (min_le_left _ _)]
  have h₂ : L ≤ 1 / s^2 := by
    apply (le_div_iff₀ (by positivity : 0 < s^2)).mpr
    have hh := (le_div_iff₀ (Real.sqrt_pos.mpr hL)).mp h₁
    have hsq := pow_le_pow_left₀ (by positivity) hh 2
    rw [mul_pow,Real.sq_sqrt hL.le,one_pow] at hsq
    rwa [mul_comm]
  have hsc (y : M) : metricScalarAt g y ≤ 1 / s^2 := by
    refine (scalar_le_norm g y).trans (le_trans ?_ h₂)
    exact (mul_le_mul_of_nonneg_left (hB y) (sq_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)
  have ric : BonnetMyers.RicciBoundedBelow g (-(((N - 1 : ℕ) : ℝ) * (0:ℝ)^2)) := by
    intro y v
    simpa [metricRicciAt_apply_eq_ricciTensor] using ricci_nonneg hk y (hb y) v
  refine ⟨D,hd,fun p => ?_⟩
  have vol := hn.2 p s hs (fun y _ => hsc y)
  simp only [riemannianBallOf, riemannianEDistOf_eq_riemannianEDist g hE] at vol
  have inj := intrInj_ge_vol_of_ball g hE p (ρ:=8*s) (R:=8*s) (r₀:=s) (s:=s) (q:=0)
    hK (by linarith) le_rfl hpi (hRm p) he (by linarith) (by linarith) (by linarith)
    (by linarith) le_rfl ric vol
  exact exists_intrinsic_ball_chart g hE p
    (Jacobi.intrinsicFrame_localOn_of_gronwall g hE p hK.le (show D ≤ 8*s by linarith)
      (hRm p) (fun a ha had => he a ha (by linarith)))
    (Comparison.InjectivityRadius.intrinsicInjOn_ball g hE p (r := D) (lt_of_lt_of_le ratio inj))

end Radius
end AncientKRF
end

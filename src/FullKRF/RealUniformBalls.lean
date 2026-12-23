import KRFRank.UniformBalls

/-! # Uniform normal balls under a nonnegative Ricci bound -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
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
  {g : SmoothRiemannianMetric I M} {κ D s K : ℝ}

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup TensorField.tangentSpaceNormedSpace
attribute [local instance] measurableE borelE
local notation "N" => Module.finrank ℝ E
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [CompleteSpace E] [T2Space (TangentBundle I M)] [ConnectedSpace M]

variable [BoundarylessManifold I M]

theorem uniform_of_ricci (hE : IsMetricNorm (I := I) g) (hb : ∀ y, ∀ v : TangentSpace I y,
      0 ≤ metricRicciAt g y (vec2 v v)) (hn : SliceNoncollapsed g κ)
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
    simpa [metricRicciAt_apply_eq_ricciTensor] using hb y v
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

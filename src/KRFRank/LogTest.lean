import KRFRank.ClosestPair

/-! # A logarithmic penalty at a touching energy curve -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Topology Manifold ContDiff NNReal ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Exponential.Intrinsic
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Frankel
open Sphere.Ray
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {g : SmoothRiemannianMetric I M}
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative


variable {c : ℝ → M} {L : ℝ} {V : ∀ t, TangentSpace I (c t)} {J : TangentJ I M}
  {hn : IsMetricNorm (I := I) (M := M) g} {A B : Set M}
local notation "vel" => fun t : ℝ => mfderiv Iᵣ I c t (1:ℝ)



def TwoDerivs (P : ℝ → ℝ) : Prop :=
  Differentiable ℝ P ∧ DifferentiableAt ℝ (deriv P) 0

theorem TwoDerivs.add {P Q : ℝ → ℝ} (hp : TwoDerivs P) (hq : TwoDerivs Q) :
    TwoDerivs (fun s => P s + Q s) ∧
    deriv (deriv (fun s => P s + Q s)) 0 = deriv (deriv P) 0 + deriv (deriv Q) 0 := by
  have he : deriv (fun s => P s + Q s) = fun s => deriv P s + deriv Q s :=
    funext fun s => deriv_add (hp.1 s) (hq.1 s)
  refine ⟨⟨hp.1.add hq.1,?_⟩,?_⟩
  · rw [he]
    exact hp.2.add hq.2
  rw [he]
  exact deriv_add hp.2 hq.2

theorem log_test {e P : ℝ → ℝ} {L a i : ℝ} (hl : 0 < L) (h₀ : e 0 = L)
    (he : Differentiable ℝ e) (h₁ : HasDerivAt e (2*a) 0)
    (h₂ : HasDerivAt (deriv e) (2*i) 0) (hp : TwoDerivs P)
    (hm : IsLocalMin (fun s => Real.log (L * e s) + P s) 0) :
    4*a^2 ≤ 2*L*i + L^2 * deriv (deriv P) 0 := by
  let F := fun s => L * Real.exp (P 0 - P s)
  have hd (s : ℝ) : HasDerivAt F (F s * (-deriv P s)) s := by
    have h := (((hp.1 s).hasDerivAt.const_sub (P 0)).exp.const_mul L)
    unfold F
    rwa [mul_assoc]
  have hf : Differentiable ℝ F := fun s => (hd s).differentiableAt
  have hz : F 0 = L := by simp [F]
  have hmin : IsLocalMin (fun s => e s - F s) 0 := by
    filter_upwards [hm,he.continuous.continuousAt.eventually
      (lt_mem_nhds (show 0 < e 0 by rwa [h₀]))] with s hs hpos
    change 0 < e s at hpos
    change Real.log (L * e 0) + P 0 ≤ Real.log (L * e s) + P s at hs
    rw [h₀,Real.log_mul hl.ne' hl.ne',Real.log_mul hl.ne' hpos.ne'] at hs
    have hb := Real.exp_le_exp.mpr (show Real.log L + (P 0 - P s) ≤ Real.log (e s)
      by linarith only [hs])
    rw [Real.exp_add,Real.exp_log hl,Real.exp_log hpos] at hb
    change e 0 - F 0 ≤ e s - F s
    rw [hz,h₀,sub_self]
    exact sub_nonneg.mpr hb
  have hx := hmin.deriv_eq_zero
  have hnn := second_derivative_nonneg_of_isLocalMin hmin (he.sub hf)
  have heq : deriv (fun s => e s - F s) =
      fun s => deriv e s - F s * (-deriv P s) :=
    funext fun s => ((he s).hasDerivAt.sub (hd s)).deriv
  simp only [heq,h₁.deriv,hz] at hx
  rw [heq] at hnn
  change 0 ≤ deriv (deriv e - F * -deriv P) 0 at hnn
  rw [(h₂.sub ((hd 0).mul hp.2.hasDerivAt.neg)).deriv,hz] at hnn
  have hh : 2*a = L * (-deriv P 0) := sub_eq_zero.mp hx
  change 0 ≤ 2*i - (L * (-deriv P 0) * (-deriv P 0) + L * (-deriv (deriv P) 0)) at hnn
  have he' : (2*a)^2 = (L * (-deriv P 0))^2 := congrArg (fun r : ℝ => r^2) hh
  linarith only [he',mul_nonneg hl.le hnn]


end AncientKRF.Frankel
end

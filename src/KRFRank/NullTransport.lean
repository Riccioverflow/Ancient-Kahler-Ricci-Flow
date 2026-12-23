import KRFRank.PlaneBound
import DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation.Basic
import Mathlib.Analysis.ODE.Gronwall

/-! # Parallel translation preserves the null sections of a positive Ricci product slice -/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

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


open FiberMetric
open DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation

structure ProductSlice (g : SmoothRiemannianMetric I M) (J : TangentJ I M) : Prop where
  dim : Module.finrank ℝ E = 4
  kahler : IsKahler g J
  bk : ∀ x, BKAt g J x
  lower : ∃ α > (0:ℝ), ∀ x, ∀ v : TangentSpace I x, α * g.inner x v v ≤ ricciTensor g x v v
  split : ∀ x, ∃ e, ProductAt g J x e ∧ VanishingMixed g x e

omit [BoundarylessManifold I M] in
theorem stationary_section (hγ : ContMDiff Iᵣ I ∞ γ)
    {U V : ∀ s, TangentSpace I (γ s)} {t : ℝ}
    (hU : Stationary g γ U t) (hV : Stationary g γ V t) :
    HasDerivAt (fun r => paperRm g (γ r) (U r) (V r) (U r) (V r))
      (-dRm g (γ t) (mfderiv Iᵣ I γ t (1:ℝ)) (U t) (V t) (U t) (V t)) t := by
  let A := ![U,V,U,V]
  have ha (i : Fin 4) : Stationary g γ (A i) t := by
    fin_cases i <;> first | exact hU | exact hV
  have eq (r : ℝ) : (fun i => A i r) = vec4 (I := I) (U r) (V r) (U r) (V r) := by
    funext i
    fin_cases i <;> rfl
  have hh := (stationary_derivative (metricRm04 g) hγ A ha).neg
  simp only [eq] at hh
  exact hh

theorem ProductSlice.null_transport (h : ProductSlice g J)
    (hγ : ContMDiff Iᵣ I ∞ γ) {a b : ℝ}
    {U V : ∀ s, TangentSpace I (γ s)}
    (hU : ∀ t ∈ Icc a b, Stationary g γ U t)
    (hV : ∀ t ∈ Icc a b, Stationary g γ V t)
    (hz : paperRm g (γ a) (U a) (V a) (U a) (V a) = 0) :
    ∀ t ∈ Icc a b, paperRm g (γ t) (U t) (V t) (U t) (V t) = 0 := by
  obtain ⟨α,hα,hl⟩ := h.lower
  let w := fun t => mfderiv Iᵣ I γ t (1:ℝ)
  let f := fun t => paperRm g (γ t) (U t) (V t) (U t) (V t)
  let f' := fun t => -dRm g (γ t) (w t) (U t) (V t) (U t) (V t)
  have hd (t) (ht : t ∈ Icc a b) : HasDerivAt f (f' t) t :=
    stationary_section hγ (hU _ ht) (hV _ ht)
  let B := fun t => Real.sqrt (normSq0S g (γ t) 3 (metricNabla0S g (metricRicci g) (γ t))) *
    Real.sqrt (g.inner (γ t) (w t) (w t)) / α
  have hv : ContMDiff Iᵣ I.tangent ∞ (fun t => velocityLift (𝕜 := ℝ) (I := I) γ t) :=
    fun _ => hγ.contMDiffAt.velocityLift (m := ∞) (by simp)
  have hc : ContinuousOn B (Icc a b) := by
    have hw : ContinuousOn (fun t => g.inner (γ t) (w t) (w t)) (Icc a b) :=
      continuousOn_g_inner_along_curve g hv.continuous.continuousOn hv.continuous.continuousOn
    exact (((normSq0S_smooth g (metricNabla0S g (metricRicci g))).continuous.comp
      hγ.continuous).continuousOn.sqrt.mul hw.sqrt).div_const α
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := f) (f' := f') (K := K)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hz
  intro t ht
  obtain ⟨e,he,hm⟩ := h.split (γ t)
  have hk : B t ≤ K := le_trans (le_abs_self _) (hK t (Ico_subset_Icc_self ht))
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact (he.section_variation_bound h.dim hm hα (hl _) (w t) (U t) (V t)).trans
    (mul_le_mul_of_nonneg_right hk (abs_nonneg _))

end AncientKRF.TwoPlanes
end

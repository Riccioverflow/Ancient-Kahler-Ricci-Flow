import KRFRank.SpectralCurvature
import KRFRank.SpectralTransport

/-! # A sign change on one eigenspace preserves the radial curvature matrix -/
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


open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation


open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
local notation "Rk" => Module.finrank ℝ E
variable {b : Fin (Module.finrank ℝ E) → TangentSpace I x} {ρ : Fin (Module.finrank ℝ E) → ℝ}
    {A : Fin (Module.finrank ℝ E) → ∀ t, TangentSpace I (γ t)}

namespace ParallelForm
variable (D : ParallelForm g J)

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] in
theorem signed_orth (he : D.Frame x b ρ) (i j : Fin Rk) :
    g.inner x (D.sign (ρ i) • b i) (D.sign (ρ j) • b j) = if i = j then 1 else 0 := by
  simp only [map_smul,smul_apply,smul_eq_mul,he.orth]
  split
  · subst j
    rw [mul_one,D.sign_sq]
  rw [mul_zero,mul_zero]

theorem signed_radial (he : D.Frame x b ρ) (i j : Fin Rk) (v : TangentSpace I x) :
    g.inner x (b i) (riemannOp (leviCivitaConnection g) x (b j) v v) =
      g.inner x (D.sign (ρ i) • b i)
        (riemannOp (leviCivitaConnection g) x (D.sign (ρ j) • b j) v v) := by
  rw [← eq_inner_riem,← eq_inner_riem]
  apply neg_injective
  change paperRm g x (b j) v v (b i) =
    paperRm g x (D.sign (ρ j) • b j) v v (D.sign (ρ i) • b i)
  have k := D.kahler.identities x
  conv_rhs =>
    rw [paperRm_smul,k.pair,k.skew v,paperRm_smul,k.skew (b i),k.pair v (b i)]
  by_cases h : ρ i = ρ j
  · rw [h,mul_neg,← mul_assoc,D.sign_sq,one_mul,neg_neg]
  rw [D.radial_zero he i j h]
  ring

theorem radial_bound (hγ : ContMDiff Iᵣ I ∞ γ)
    (ha : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, Stationary g γ (A i) t) :
    ∃ C ≥ (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ i j,
      |g.inner (γ t) (A i t) (riemannOp (leviCivitaConnection g) (γ t)
        (A j t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t))| ≤ C := by
  let f := fun i j t => g.inner (γ t) (A i t) (riemannOp (leviCivitaConnection g) (γ t)
        (A j t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t))
  have hv : ContMDiff Iᵣ I.tangent ∞ (fun t => velocityLift (𝕜 := ℝ) (I := I) γ t) :=
    fun _ => hγ.contMDiffAt.velocityLift (m := ∞) (by simp)
  have hc (i j) : ContinuousOn (f i j) (Icc (0:ℝ) 1) :=
    continuousOn_g_inner_along_curve g (Stationary.continuousOn hγ (ha i))
      (riemannOp_along_curve_continuousOn g hγ.continuous.continuousOn
        (Stationary.continuousOn hγ (ha j)) hv.continuous.continuousOn hv.continuous.continuousOn)
  choose K hK using fun i j => isCompact_Icc.exists_bound_of_continuousOn (hc i j)
  have hk (i j) : 0 ≤ K i j := (norm_nonneg _).trans (hK i j 0 ⟨le_rfl,zero_le_one⟩)
  have hsum (i) : 0 ≤ ∑ j, K i j := Finset.sum_nonneg (fun j _ => hk i j)
  refine ⟨∑ i, ∑ j, K i j,Finset.sum_nonneg (fun i _ => hsum i),fun t ht i j => ?_⟩
  exact (hK i j t ht).trans ((Finset.single_le_sum (s := Finset.univ)
    (f := K i) (fun a _ => hk i a) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (s := Finset.univ) (f := fun i => ∑ j, K i j)
        (fun i _ => hsum i) (Finset.mem_univ i)))



end ParallelForm
end AncientKRF.TwoPlanes
end

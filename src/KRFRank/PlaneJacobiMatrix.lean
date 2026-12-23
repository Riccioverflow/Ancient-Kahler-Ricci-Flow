import KRFRank.PlaneInvolution
import DifferentialGeometry.Geometry.Curvature.Coordinates.ChartRiemannTensor
import DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Coordinates

/-! # Reflection in a parallel plane leaves the radial curvature matrix unchanged -/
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

variable {A : Fin 4 → ∀ t, TangentSpace I (γ t)} {e : Fin 4 → TangentSpace I x}


omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E]
    [FiniteDimensional ℝ E] in
theorem Adapted.signed_orth (he : Adapted g J x e) (i j : Fin 4) :
    g.inner x (signPlane i • e i) (signPlane j • e j) = if i = j then 1 else 0 := by
  simp only [map_smul,smul_apply,smul_eq_mul,he.orth]
  split
  · subst j
    rw [mul_one,signPlane_sq]
  rw [mul_zero,mul_zero]

theorem ProductAt.signed_radial (he : ProductAt g J x e) (i j : Fin 4)
    (v : TangentSpace I x) :
    g.inner x (e i) (riemannOp (leviCivitaConnection g) x (e j) v v) =
      g.inner x (signPlane i • e i)
        (riemannOp (leviCivitaConnection g) x (signPlane j • e j) v v) := by
  rw [← eq_inner_riem,← eq_inner_riem]
  apply neg_injective
  change paperRm g x (e j) v v (e i) = paperRm g x (signPlane j • e j) v v (signPlane i • e i)
  rw [he.formula,he.formula]
  fin_cases i <;> fin_cases j <;> norm_num [area,he.orth,signPlane,firstPlane]

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem Stationary.smul {U : ∀ t, TangentSpace I (γ t)} {t : ℝ} (h : Stationary g γ U t)
    (c : ℝ) : Stationary g γ (fun s => c • U s) t := by
  constructor
  · rw [chartRepAt_smul]
    exact h.1.const_smul c
  rw [covDerivAlong_smul,h.2,smul_zero]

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

end AncientKRF.TwoPlanes
end

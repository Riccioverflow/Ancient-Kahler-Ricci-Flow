import KRFRank.ParallelSegment
import KRFRank.PlaneJacobi

/-! # Uniqueness of smooth Jacobi fields on an arbitrary positive interval -/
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
open KahlerIdentities
open Soliton
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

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
open DifferentialGeometry.Geometry.Geodesic.Equation
variable {b c k t : ℝ} {Y Z : ∀ t, TangentSpace I (γ t)}


theorem radial_bound_segment {A : Fin (Module.finrank ℝ E) → ∀ t, TangentSpace I (γ t)}
    (hb : 0 < b) (hγ : ContMDiff Iᵣ I ∞ γ)
    (ha : ∀ i, ∀ t ∈ Icc (0:ℝ) b, Stationary g γ (A i) t) :
    ∃ C ≥ (0:ℝ), ∀ t ∈ Icc (0:ℝ) b, ∀ i j,
      |g.inner (γ t) (A i t) (riemannOp (leviCivitaConnection g) (γ t)
        (A j t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t))| ≤ C := by
  let f := fun i j t => g.inner (γ t) (A i t) (riemannOp (leviCivitaConnection g) (γ t)
        (A j t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t))
  have hv : ContMDiff Iᵣ I.tangent ∞ (fun t => velocityLift (𝕜 := ℝ) (I := I) γ t) :=
    fun _ => hγ.contMDiffAt.velocityLift (m := ∞) (by simp)
  have hc (i j) : ContinuousOn (f i j) (Icc (0:ℝ) b) :=
    continuousOn_g_inner_along_curve g (Stationary.continuousOn hγ (ha i))
      (riemannOp_along_curve_continuousOn g hγ.continuous.continuousOn
        (Stationary.continuousOn hγ (ha j)) hv.continuous.continuousOn hv.continuous.continuousOn)
  choose K hK using fun i j => isCompact_Icc.exists_bound_of_continuousOn (hc i j)
  have hk (i j) : 0 ≤ K i j := (norm_nonneg _).trans (hK i j 0 ⟨le_rfl,hb.le⟩)
  have hsum (i) : 0 ≤ ∑ j, K i j := Finset.sum_nonneg (fun j _ => hk i j)
  refine ⟨∑ i, ∑ j, K i j,Finset.sum_nonneg (fun i _ => hsum i),fun t ht i j => ?_⟩
  exact (hK i j t ht).trans ((Finset.single_le_sum (s := Finset.univ)
    (f := K i) (fun a _ => hk i a) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (s := Finset.univ) (f := fun i => ∑ j, K i j)
        (fun i _ => hsum i) (Finset.mem_univ i)))

structure JacobiLine (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (Y : ∀ t, TangentSpace I (γ t)) : Prop where
  diff : ∀ t, DifferentiableAt ℝ (chartRepAt (I := I) γ Y t) t
  diff' : ∀ t, DifferentiableAt ℝ
    (chartRepAt (I := I) γ (fun s => covDerivAlong (I := I) g γ Y s) t) t
  ode : ∀ t, Jacobi.IsJacobiAt (I := I) g γ Y t

theorem JacobiLine.unique [NeZero (Module.finrank ℝ E)] (hY : JacobiLine g γ Y)
    (hZ : JacobiLine g γ Z) (hk : IsKahler g J) (hc : ContMDiff Iᵣ I ∞ γ)
    (hi : Y 0 = Z 0) (hd : covDerivAlong g γ Y 0 = covDerivAlong g γ Z 0)
    (hb : 0 ≤ b) : Y b = Z b := by
  rcases hb.eq_or_lt with rfl | hb
  · exact hi
  let : NeZero (Module.finrank ℝ (TangentSpace I (γ 0))) := ⟨NeZero.ne Rk⟩
  obtain ⟨e,he⟩ := exists_orthonormal_basis g (γ 0)
  choose A ha hp _ using fun i => segment_line hk hc hb (e i)
  have ho (t) (ht : t ∈ Icc 0 b) (i j) :
      g.inner (γ t) (A i t) (A j t) = if i = j then (1:ℝ) else 0 := by
    rw [(hp i).inner (hp j) hc ht,ha,ha,he]
  obtain ⟨C,hC,hB⟩ := radial_bound_segment hb hc hp
  exact Jacobi.jacobi_unique (I := I) (n := ∞) (by simp)
    g γ A Y Z hC (fun t _ => hc t) (fun i t ht => (hp i t ht).1)
    (fun i t ht => (hp i t ht).2) ho (fun _ _ => by rw [Fintype.card_fin]; rfl)
    (fun t _ => hY.diff t) (fun t _ => hZ.diff t) (fun t _ => hY.diff' t)
    (fun t _ => hZ.diff' t) (fun t _ => hY.ode t) (fun t _ => hZ.ode t)
    hB hb.le hi hd b ⟨hb.le,le_rfl⟩

end AncientKRF.TwoPlanes
end

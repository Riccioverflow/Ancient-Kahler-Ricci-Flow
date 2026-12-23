import KRFRank.RoundDirection
import KRFRank.ParallelSegment
import KRFRank.KahlerOperator

/-! # Transport of the maximal holomorphic sectional curvature along unit geodesics -/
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
open TensorNabla TensorNabla.Regularity

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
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

local notation "V" => velocity (I := I) γ
local notation "W" => (fun t => J (γ t) (V t))



structure RoundMaximum (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (k : ℝ) : Prop where
  kahler : IsKahler g J
  parallel : ∀ y, metricNabla0S g (metricRm04 g) y = 0
  bk : ∀ y, NonnegBK (paperRm g y) (J y)
  positive : 0 < k
  upper : ∀ y z, g.inner y z z = 1 → bisec (paperRm g y) (J y) z z ≤ k^2

omit [CompleteSpace E] [BoundarylessManifold I M] in
theorem stationary_turn (hk : IsKahler g J)
    (hc : ContMDiff Iᵣ I ∞ γ) (hg : IsGeodesic g γ) (t : ℝ) :
    Stationary g γ W t := by
  have hv : ContMDiff Iᵣ I.tangent ∞
      (fun t => (⟨γ t,V t⟩ : TangentBundle I M)) :=
    fun _ => hc.contMDiffAt.velocityLift (m := ∞) (by simp)
  obtain ⟨hd,he⟩ := Cover.rotate_along hk V t (hv t)
  refine ⟨(mdifferentiableAt_tangentField_iff.mp (hd.mdifferentiableAt (by decide))).2,?_⟩
  exact he.trans (by rw [(velocity_stationary hc hg t).2,map_zero])

omit [BoundarylessManifold I M] in
theorem RoundMaximum.constant (h : RoundMaximum g J k)
    (hc : ContMDiff Iᵣ I ∞ γ) (hg : IsGeodesic g γ) (t : ℝ) :
    bisec (paperRm g (γ t)) (J (γ t)) (V t) (V t) =
    bisec (paperRm g (γ 0)) (J (γ 0)) (V 0) (V 0) := by
  let A : Fin 4 → ∀ t, TangentSpace I (γ t) := ![V,W,V,W]
  let f := fun t => metricRm04 g (γ t) (fun i => A i t)
  have hd (r : ℝ) : HasDerivAt f 0 r := by
    have hh (i) : Stationary g γ (A i) r := by
      fin_cases i <;> first | exact velocity_stationary hc hg r | exact stationary_turn h.kahler hc hg r
    have he := stationary_derivative (metricRm04 g) hc A hh
    rw [h.parallel] at he
    exact he
  have he (r : ℝ) : bisec (paperRm g (γ r)) (J (γ r)) (V r) (V r) = -f r := by
    unfold f bisec paperRm
    rw [metricRm04StandardAt_apply,metricRm04_apply]
    congr 2
    funext i
    fin_cases i <;> rfl
  rw [he,he]
  exact congrArg Neg.neg (is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0)

omit [BoundarylessManifold I M] in
theorem RoundMaximum.transport (h : RoundMaximum g J k) (hc : ContMDiff Iᵣ I ∞ γ)
    (hg : IsGeodesic g γ) (h₀ : MaxLine g J (V 0) (k^2)) (t : ℝ) :
    MaxLine g J (V t) (k^2) := by
  have hd (r : ℝ) : HasDerivAt (fun s => g.inner (γ s) (V s) (V s)) 0 r := by
    have hv := velocity_stationary hc hg r
    have he := FirstVariation.inner_deriv_at (I := I) (by decide) g γ V V r (hc r) hv.1 hv.1
    rw [hv.2,map_zero,zero_apply,map_zero,add_zero] at he
    exact he
  have hu := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  exact ⟨h.kahler,h.bk _,hu.trans h₀.unit,(h.constant hc hg t).trans h₀.value,h.upper _⟩

theorem MaxLine.radial (h : MaxLine g J u c) :
    riemannOp (leviCivitaConnection g) x (J x u) u u = c • J x u := by
  apply LeviCivita.Koszul.eq_of_inner_eq g
  intro w
  change g.inner x (riemannOp (metricCov g) x (J x u) u u) w = _
  rw [g.symm x _ w,inner_operator,(h.kahler.identities x).skew,neg_neg,h.third,
    map_smul,smul_apply,smul_eq_mul]


end AncientKRF.TwoPlanes
end

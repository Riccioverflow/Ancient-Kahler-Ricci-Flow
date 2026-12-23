import KRFRank.GeodesicPotential
import KRFRank.FirstReturn
import DifferentialGeometry.Analysis.Calculus.Derivative.Curve

/-! # The curvature equation along a geodesic tangent to the gradient -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open TwoPlanes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}
variable {U V : ∀ s, TangentSpace I (γ s)} {t : ℝ} {A : M ≃ₘ⟮I,I⟯ M}

open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Geodesic.Equation
variable {b : ℝ}

variable {f : C^∞⟮I,M;ℝ⟯}

local notation "D" => velocity (I := I) γ

open DifferentialGeometry.Analysis.Calculus

def slopeOn (g : SmoothRiemannianMetric I M) (f : C^∞⟮I,M;ℝ⟯) (γ : ℝ → M) (t : ℝ) : ℝ :=
  g.inner (γ t) (gradFun g f (γ t)) (velocity (I := I) γ t)

def bendOn (g : SmoothRiemannianMetric I M) (f : C^∞⟮I,M;ℝ⟯) (γ : ℝ → M) (t : ℝ) : ℝ :=
  hessFun g f (γ t) (velocity (I := I) γ t) (velocity (I := I) γ t)

def PositiveSections (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ x, ∀ v w : TangentSpace I x, g.inner x v v = 1 → g.inner x w w = 1 →
    g.inner x v w = 0 → 0 < paperRm g x v w v w

omit [CompleteSpace E] [T2Space M] [I.Boundaryless] in
theorem potential_deriv (g : SmoothRiemannianMetric I M) (f : C^∞⟮I,M;ℝ⟯)
    (hc : ContMDiff Iᵣ I ∞ γ) (t : ℝ) :
    HasDerivAt (fun s => f (γ s)) (slopeOn g f γ t) t := by
  have he : slopeOn g f γ t = mvfderiv (I := I) (f : M → ℝ) (γ t) (D t) :=
    inner_gradientFun g f (γ t) (D t)
  rw [he]
  exact hasDerivAt_comp_mfderiv_along I f γ t
    (f.contMDiff.mdifferentiable (by simp) _) (hc.mdifferentiable (by simp) _)

omit [CompleteSpace E] in
theorem slope_deriv (f : C^∞⟮I,M;ℝ⟯) (hc : ContMDiff Iᵣ I ∞ γ) (hg : IsGeodesic g γ) (t : ℝ) :
    HasDerivAt (slopeOn g f γ) (bendOn g f γ t) t :=
  grad_pair_deriv f hc (velocity_stationary hc hg t)

theorem hess_radial_deriv (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1)
    (hc : ContMDiff Iᵣ I ∞ γ) (hu : Stationary g γ U t)
    (hr : gradFun g f (γ t) = slopeOn g f γ t • D t) :
    let x := γ t
    let u := U t
    HasDerivAt (fun s => hessFun g f (γ s) (U s) (U s))
      (-(slopeOn g f γ t) * (paperRm g x u (D t) u (D t) +
        paperRm g x (J x u) (D t) (J x u) (D t))) t := by
  have h := hess_pair_deriv hk hs hc hu
  have he (u : TangentSpace I (γ t)) :
      metricRm04 g (γ t) (vec4 u (D t) (gradFun g f (γ t)) u) =
        slopeOn g f γ t * paperRm g (γ t) u (D t) u (D t) := by
    have k := hk.identities (γ t)
    rw [hr]
    change metricRm04StandardAt g (γ t) u (D t) _ u = _
    rw [show metricRm04StandardAt g (γ t) u (D t) (slopeOn g f γ t • D t) u =
        -paperRm g (γ t) u (D t) (slopeOn g f γ t • D t) u by simp [paperRm],
      k.pair,paperRm_smul,k.skew (D t) u,mul_neg,neg_neg]
  dsimp only at h ⊢
  rw [he,he,← mul_add,← neg_mul] at h
  exact h

end AncientKRF.Soliton
end

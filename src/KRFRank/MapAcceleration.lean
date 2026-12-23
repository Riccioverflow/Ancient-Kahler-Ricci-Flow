import KRFRank.MapAlong
import KRFRank.HamHessian
import KRFRank.RadialEquation

/-! # The scalar second derivative along an image geodesic -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Soliton
open TwoPlanes Symmetry DifferentialGeometry.Geometry.Operator
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {e : E → M}


variable {x : M} {A : M ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ M} {t a σ : ℝ}
variable {hk : IsKahler g J}
local notation "Rk" => Module.finrank ℝ E




open Rectangles
open Connection.ParallelTransport.AlongCurve
open Connection.ParallelTransport.Derivative
open Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open Parallel
variable {i : M → M} {c : ℝ → M} {u v : TangentSpace 𝓘(ℝ,E) x}
local notation "Vx" => (TangentSpace I₁ : M → Type _)
local notation "Dc" => fun t : ℝ => mfderiv Iᵣ I₁ c t (1:ℝ)


open Variation Hamiltonian
variable [T2Space M]

theorem potential_second (g : SmoothRiemannianMetric I₁ M) (f : C^∞⟮I₁,M;ℝ⟯)
    (hc : ContMDiff Iᵣ I₁ ∞ c) (t : ℝ) :
    deriv (deriv (fun s => f (c s))) t =
      hessFun g f (c t) (Dc t) (Dc t) +
      g.inner (c t) (gradFun g f (c t)) (covDerivAlong g c Dc t) := by
  have he : deriv (fun s => f (c s)) = slopeOn g f c :=
    funext fun s => (potential_deriv g f hc s).deriv
  rw [he]
  let G := gradG g f
  have hV := ((contMDiffAt_tangentField_iff (V := fun s => G (c s))).mp
    ((G.contMDiff.comp hc) t)).2.differentiableAt (by simp)
  have hW := ((contMDiffAt_tangentField_iff (V := Dc)).mp
    ((hc t).velocityLift (m := ∞) (by simp))).2.differentiableAt (by simp)
  have hh := FirstVariation.inner_deriv_at (by simp) g c (fun s => G (c s)) Dc t (hc t) hV hW
  rw [Covariant.covDerivAlong_restrict_eq_leviCivita g c G t hc
    (G.contMDiff.mdifferentiableAt (by decide))] at hh
  rw [← inner_hess]
  exact hh.deriv

theorem second_image (g : SmoothRiemannianMetric I₁ M) (f : C^∞⟮I₁,M;ℝ⟯)
    (hi : ContMDiff I₁ I₁ ∞ i) (hc : ContMDiff Iᵣ I₁ ∞ c) (hg : IsGeodesic g c) (t : ℝ) :
    deriv (deriv (fun s => f (i (c s)))) t =
      hessFun g f (i (c t)) (mfderiv I₁ I₁ i (c t) (Dc t)) (mfderiv I₁ I₁ i (c t) (Dc t)) +
      g.inner (i (c t)) (gradFun g f (i (c t))) (secondFundamentalFormAmbientAt g g i (c t)
        (Dc t) (Dc t)) := by
  have h := potential_second g f (hi.comp hc) t
  have ha := map_along g hi hc Dc t (hc.contMDiffAt.velocityLift (m := ∞) (by simp))
  have hd : covDerivAlong g c Dc t = 0 := (velocity_stationary hc hg t).2
  rw [hd,map_zero,zero_add] at ha
  have he (s : ℝ) : mfderiv Iᵣ I₁ (i ∘ c) s (1:ℝ) = mfderiv I₁ I₁ i (c s) (Dc s) :=
    mfderiv_comp_apply s (hi.mdifferentiableAt (by decide)) (hc.mdifferentiableAt (by decide)) _
  simp only [he] at h
  erw [ha] at h
  exact h


end AncientKRF.Soliton
end

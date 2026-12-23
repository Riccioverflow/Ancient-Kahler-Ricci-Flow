import FullKRF.PicHolonomy
import KRFRank.BlockAgreement
import KRFRank.LocalIsometry

/-! # Local orthonormal frames adapted to the real and complex zero planes -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

open CurvatureTrace Continuation
open DifferentialGeometry.Geometry.Metric
namespace Jacobi
local notation "EndX" => Tx →L[ℝ] Tx
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "FEnd" => Eₙ →L[ℝ] Eₙ
variable {y z₀ : M} {P Q : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x}
    {A : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) y}
    {S : Set M} {X : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → SmoothField (𝓡 n) M}
    {L : ∀ y : M, TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y}

open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction
omit [SigmaCompactSpace M]
structure MovingFrame (G : SmoothRiemannianMetric Iₙ M) (s : Set M)
    (X : Fin rnk → SmoothField Iₙ M) : Prop where
  orth : ∀ y ∈ s, ∀ i j, G.inner y (X i y) (X j y) = if i = j then 1 else 0
  move : ∀ y ∈ s, ∀ z ∈ s, ∃ A : TangentSpace Iₙ y ≃ₗ[ℝ] TangentSpace Iₙ z,
    PreservesZero G (x := y) (y := z) A ∧ ∀ i, A (X i y) = X i z

section
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
variable [T2Space (TangentBundle (𝓡 n) M)]


omit [T2Space M] in
theorem radial_transport (G : SmoothRiemannianMetric Iₙ M) (x : M) :
    ∀ᶠ y in 𝓝 x, ∃ A : TangentSpace Iₙ x ≃ₗ[ℝ] TangentSpace Iₙ y,
      Transport G (p := x) (q := y) A ∧
      ∀ w, A w = radialTransportSection G x w y := by
  filter_upwards [nearby_radial_paths G x] with y hy
  obtain ⟨γ,hγ,h₀,h₁,hs⟩ := hy
  let W (v : Eₙ) (s : ℝ) := radialTransportSection G x v (γ s)
  have hh : ∃ A : TangentSpace Iₙ (γ 0) ≃ₗ[ℝ] TangentSpace Iₙ (γ 1),
      Transport G (p := γ 0) (q := γ 1) A ∧ ∀ v : Eₙ, A (W v 0) = W v 1 := by
    refine ⟨_,Transport.step hγ zero_lt_one,fun v => ?_⟩
    exact (stationary_endpoint (g := G) hγ zero_lt_one (W v) (fun t _ => hs v t)).symm
  have hz (a : Eₙ) : radialTransportSection G x a x = a :=
    radialTransportSection_center G x a 0
      (by change ‖(0:Eₙ)‖ < _; rw [norm_zero]; exact Geodesic.radialRadius_pos G x)
  let P (p q : M) := ∃ A : TangentSpace Iₙ p ≃ₗ[ℝ] TangentSpace Iₙ q,
    Transport G (p := p) (q := q) A ∧
    ∀ v : Eₙ, A (radialTransportSection G x v p) = radialTransportSection G x v q
  obtain ⟨A,hA,he⟩ := (congrArg₂ P h₀ h₁).mp hh
  exact ⟨A,hA,fun v => (congrArg A (hz v)).symm.trans (he v)⟩

theorem moving_frame [LocallyPathConnectedSpace M] (h : ParallelNull G) (x : M) :
    ∃ s : Set M, x ∈ s ∧ IsOpen s ∧ IsPathConnected s ∧ ∃ X, MovingFrame G s X := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis G x
  obtain ⟨_,X,_,_,hX⟩ := exists_localized_radial_transport_sections G x e
  obtain ⟨s,⟨ho,hx,hc⟩,hs⟩ :=
    (isOpen_isPathConnected_basis x).mem_iff.mp (hX.and (radial_transport G x))
  have hm (y : M) (hy : y ∈ s) : ∃ A : TangentSpace Iₙ x ≃ₗ[ℝ] TangentSpace Iₙ y,
      Transport G (p := x) (q := y) A ∧ ∀ i, X i y = A (e i) := by
    obtain ⟨h₁,A,hA,h₂⟩ := hs hy
    exact ⟨A,hA,fun i => (h₁ i).trans (h₂ _).symm⟩
  refine ⟨s,hx,ho,hc,X,?_,?_⟩
  · intro y hy i j
    obtain ⟨A,hA,h₁⟩ := hm y hy
    rw [h₁,h₁,(hA.preserves h).metric,he]
  intro y hy z hz
  obtain ⟨A,hA,h₁⟩ := hm y hy
  obtain ⟨B,hB,h₂⟩ := hm z hz
  refine ⟨_,(hA.symm.trans hB).preserves h,fun i => ?_⟩
  change B (A.symm (X i y)) = _
  rw [h₁,h₂,A.symm_apply_apply]
end

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end

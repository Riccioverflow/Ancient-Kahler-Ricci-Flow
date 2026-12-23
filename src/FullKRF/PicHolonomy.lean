import FullKRF.PicRotate

/-! # Holonomy along finite chains of smooth segments and the action on null planes -/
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

open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction
open Rigidity
namespace Jacobi

/-- Isometries of tangent spaces obtained by parallel transport along finitely
many smooth segments, allowing reversal of a segment. -/
inductive Transport (G : SmoothRiemannianMetric Iₙ M) :
    ∀ {p q : M}, (TangentSpace Iₙ p ≃ₗ[ℝ] TangentSpace Iₙ q) → Prop where
  | refl (p : M) : Transport G (p := p) (q := p) (LinearEquiv.refl ℝ (TangentSpace Iₙ p))
  | step {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ,ℝ) Iₙ ∞ γ) {b : ℝ} (hb : 0 < b) :
      Transport G (p := γ 0) (q := γ b) (parallelTransportLinearEquivOnIcc G γ
        (hγ.of_le (by decide)) hb)
  | trans {p q r : M} {A : TangentSpace Iₙ p ≃ₗ[ℝ] TangentSpace Iₙ q}
      {B : TangentSpace Iₙ q ≃ₗ[ℝ] TangentSpace Iₙ r} :
      Transport G (p := p) (q := q) A → Transport G (p := q) (q := r) B →
      Transport G (p := p) (q := r) (A.trans B)
  | symm {p q : M} {A : TangentSpace Iₙ p ≃ₗ[ℝ] TangentSpace Iₙ q} :
      Transport G (p := p) (q := q) A → Transport G (p := q) (q := p) A.symm

def RotationHolonomy (G : SmoothRiemannianMetric Iₙ M) (p : M) : Prop :=
  ∀ a b : TangentSpace Iₙ p, ∀ r : ℝ,
    Transport G (p := p) (q := p) (rotate (r • rotation G a b))

omit [SigmaCompactSpace M] [T2Space M]
theorem Transport.preserves (h : ParallelNull G) {p q : M}
    {A : TangentSpace Iₙ p ≃ₗ[ℝ] TangentSpace Iₙ q} (ha : Transport G (p := p) (q := q) A) :
    PreservesZero G (x := p) (y := q) A := by
  induction ha with
  | refl _ => exact ⟨fun _ _ => rfl,fun _ _ => Iff.rfl⟩
  | step hγ hb => exact h hγ hb
  | @trans p q r A B _ _ h₁ h₂ =>
    refine ⟨fun a b => (h₂.metric _ _).trans (h₁.metric _ _),fun u v => ?_⟩
    exact (h₂.null (A u.1,A u.2) (A v.1,A v.2)).trans (h₁.null u v)
  | @symm p q A _ he =>
    constructor
    · intro a b
      simpa only [LinearEquiv.apply_symm_apply] using (he.metric (A.symm a) (A.symm b)).symm
    intro u v
    simpa only [LinearEquiv.apply_symm_apply] using
      (he.null (A.symm u.1,A.symm u.2) (A.symm v.1,A.symm v.2)).symm

theorem RotationHolonomy.rotations (h : ParallelNull G) (hk : RotationHolonomy G x) :
    Rotations G x := fun a b r => (hk a b r).preserves h

end Jacobi

end Deform

end Isotropic

end Paper
end AncientKRF
end

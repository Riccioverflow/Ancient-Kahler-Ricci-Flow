import FullKRF.PicComparisonSupport

/-! # Transported zeros would annihilate the affine representative -/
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

open Rigidity Einstein
namespace Comparison
variable {D : ∀ x : M, Rigidity.Operator (TangentSpace (𝓡 n) x)}

open Simons Simons.Reaction
open scoped RealInnerProductSpace
variable {P₀ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡 n) x} {c : ℝ}
local notation "e₀" => stdOrthonormalBasis ℝ Eₙ
local notation "soV" => generators (innerₗ Eₙ)
local notation "Curv" => Rigidity.Operator Eₙ

open TensorNorm DualSlice
namespace Reference
variable {C : Reference G}
local notation "Test" => Curv →L[ℝ] ℝ

/-- Vanishing is preserved by each finite composition of parallel transports. -/
def CarriesZeros (C : Reference G) : Prop :=
  ∀ ⦃x y : M⦄ ⦃P : Eₙ ≃ₗ[ℝ] TangentSpace Iₙ x⦄
    ⦃A : TangentSpace Iₙ x ≃ₗ[ℝ] TangentSpace Iₙ y⦄,
    C.Fits (x := x) P → Transport G (p := x) (q := y) A →
    ∀ p ∈ C.dual, p (back P (operator G x)) = 0 →
      p (back (P.trans A) (operator G y)) = 0

theorem strict_of_transport [CompactSpace M] [NeZero n]
    (hz : C.CarriesZeros) (hf : C.Fits (x := x) P₀) {p : Test} (hp : p ∈ C.dual) :
    0 < p (back P₀ (operator G x)) := by
  refine lt_of_le_of_ne (hf.nonneg hp) ?_
  intro h
  let l := p.toLinearMap.comp (back P₀).toLinearMap
  have hker : Submodule.span ℝ (orbitAt G x) ≤ LinearMap.ker l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,A,hA,rfl⟩
    exact hz hf hA p hp h.symm
  have he : p (back P₀ (C.D x)) = 0 := hker (mem_span (C.affine x))
  rw [hf.2,hp.1] at he
  exact one_ne_zero he

theorem exists_fits [NeZero n] [ConnectedSpace M] (C : Reference G)
    (hc : RiemannianMetricComplete G) (y : M) :
    ∃ P : Eₙ ≃ₗ[ℝ] TangentSpace Iₙ y, C.Fits (x := y) P := by
  obtain ⟨x,P,hP,hx⟩ := C.origin
  have hf : C.Fits (x := x) P := ⟨hP,hx⟩
  obtain ⟨γ,hγ,h₀,h₁⟩ := join_points hc x y
  subst x
  subst y
  exact ⟨_,hf.move (Transport.step hγ zero_lt_one)⟩

end Reference

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end

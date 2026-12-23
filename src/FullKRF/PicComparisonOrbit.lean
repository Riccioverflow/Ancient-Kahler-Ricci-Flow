import FullKRF.EinsteinCenter
import FullKRF.PicMovingFrame
import FullKRF.PicNullEverywhere
import FullKRF.TangentOperator

/-! # A holonomy-invariant point in the affine span of transported curvature -/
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

def orbitAt (G : SmoothRiemannianMetric Iₙ M) (x : M) : Set (Operator (TangentSpace Iₙ x)) :=
  {T | ∃ y : M, ∃ A : TangentSpace Iₙ x ≃ₗ[ℝ] TangentSpace Iₙ y,
    Transport G (p := x) (q := y) A ∧ T = back A (operator G y)}

def Coherent (G : SmoothRiemannianMetric Iₙ M) (D : ∀ x : M, Operator (TangentSpace Iₙ x)) :=
  ∀ ⦃x y : M⦄ ⦃A : TangentSpace Iₙ x ≃ₗ[ℝ] TangentSpace Iₙ y⦄,
    Transport G (p := x) (q := y) A → back A (D y) = D x

omit [SigmaCompactSpace M] in
theorem mem_orbit (G : SmoothRiemannianMetric Iₙ M) (x : M) : operator G x ∈ orbitAt G x :=
  ⟨x,_,Transport.refl x,rfl⟩

omit [SigmaCompactSpace M] in
theorem move_orbit (ha : Transport G (p := x) (q := y) A) :
    ∀ T ∈ orbitAt G y, back A T ∈ orbitAt G x := by
  rintro _ ⟨z,B,hB,rfl⟩
  exact ⟨z,A.trans B,ha.trans hB,rfl⟩

omit [SigmaCompactSpace M] in
theorem move_direction (ha : Transport G (p := x) (q := y) A)
    {T : Operator (TangentSpace Iₙ y)} (ht : T ∈ directions (orbitAt G y)) :
    back A T ∈ directions (orbitAt G x) := by
  apply back_span A ht
  rintro _ ⟨R,hR,S,hS,rfl⟩
  rw [map_sub]
  exact in_directions (move_orbit ha _ hR) (move_orbit ha _ hS)

omit [SigmaCompactSpace M] in
theorem invariant_point (hp : ParallelNull G) (x : M) :
    ∃ T : Operator (TangentSpace Iₙ x), operator G x - T ∈ directions (orbitAt G x) ∧
      ∀ A : TangentSpace Iₙ x ≃ₗ[ℝ] TangentSpace Iₙ x, Transport G (p := x) (q := x) A →
        back A T = T := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis G x
  obtain ⟨T,hT,_,h⟩ := fixed_point (B := (G.inner x).toBilinForm)
    (mem_orbit G x) e he ⟨G.symm x⟩ (G.pos x)
  exact ⟨T,hT,fun A hA => h A (hA.preserves hp).metric (move_orbit hA) (move_orbit hA.symm)⟩

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end

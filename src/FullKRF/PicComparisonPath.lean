import FullKRF.PicComparisonConstancy

/-! # Preserving a given dual zero through finite concatenations of parallel transports -/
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


open Harnack.Local
local notation "Frames" => (Fin rnk → Eₙ)
local notation "Idx" => Fin rnk
variable {Y : Type*} [TopologicalSpace Y]

open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open TensorNabla TensorNorm
local notation "B₄" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 4
local notation "InChart" => (M × Frames)

open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation
open Harnack.Jets
variable {γ : ℝ → M} {V : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) →
    ∀ s, TangentSpace (𝓡 n) (γ s)}
local notation "v₀" => mfderiv Iᵣ Iₙ γ 0 (1:ℝ)

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Calculus
open TensorNabla.Regularity
local notation "Words" => (Fin 4 → Idx)
local notation "Row" => (Words → ℝ)
local notation "Rows" => (Idx → Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1)
local notation "Fn" => C^∞⟮Iₙ,M;ℝ⟯


open DifferentialGeometry.Geometry.Comparison.Variation
open Barrier
variable {B : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) →
    Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) 1}
    {f : C^∞⟮𝓡 n,M;ℝ⟯} {k H : ℝ}

local notation "std" => Module.finBasis ℝ Curv
variable {p q : (Rigidity.Operator (EuclideanSpace ℝ (Fin n))) →L[ℝ] ℝ}
local notation "vec" P:max => (fun i => P (e₀ i))

open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction

def Preserves (C : Reference G) {x y : M}
    (A : TangentSpace Iₙ x ≃ₗ[ℝ] TangentSpace Iₙ y) : Prop :=
  ∀ (P : Eₙ ≃ₗ[ℝ] TangentSpace Iₙ x), C.Fits (x := x) P →
    ∀ p ∈ C.dual, p (back P (operator G x)) = 0 ↔ p (back (P.trans A) (operator G y)) = 0

omit [SigmaCompactSpace M] in
theorem Fits.zero_iff (hf : C.Fits (x := x) P₀) (hp : p ∈ C.dual) :
    C.ZeroAt x (vec P₀) p ↔ p (back P₀ (operator G x)) = 0 := by
  rw [ZeroAt,record_curvature hf.1]
  exact ⟨fun h => h.2.2,fun h => ⟨hf.to_matches,hp,h⟩⟩

omit [SigmaCompactSpace M] in
theorem carries_of_steps (C : Reference G)
    (hs : ∀ {γ : ℝ → M} (hγ : ContMDiff Iᵣ Iₙ ∞ γ) {b : ℝ} (hb : 0 < b),
      C.Preserves (x := γ 0) (y := γ b) (parallelTransportLinearEquivOnIcc G γ
        (hγ.of_le (by decide)) hb)) : C.CarriesZeros := by
  have h {x y : M} {A : TangentSpace Iₙ x ≃ₗ[ℝ] TangentSpace Iₙ y}
      (ha : Transport G (p := x) (q := y) A) : C.Preserves (x := x) (y := y) A := by
    induction ha with
    | refl _ => exact fun _ _ _ _ => Iff.rfl
    | step hγ hb => exact hs hγ hb
    | @trans x y z A B hA _ ih ik =>
      exact fun P hP p hp => (ih P hP p hp).trans (ik _ (hP.move hA) p hp)
    | @symm x y A hA ih =>
      intro P hP p hp
      have hh := (ih _ (hP.move hA.symm) p hp).symm
      have e : (P.trans A.symm).trans A = P := by ext; simp
      rwa [e] at hh
  intro x y P A hP hA p hp
  exact (h hA _ hP p hp).mp

variable [CompactSpace M] [NeZero n]
theorem preserves_step (C : Reference G)
    (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hb : 0 < b)
    (hd : ∀ (p : Test) (s : ℝ) (B : Rows), IsNormal G B (γ s) →
      HasDerivAt (fun r => C.best B p (γ r)) 0 s) :
    C.Preserves (x := γ 0) (y := γ b) (parallelTransportLinearEquivOnIcc G γ
      (hγ.of_le (by decide)) hb) := by
  intro P hP p hp
  let h₂ : ContMDiff Iᵣ Iₙ (2 : ℕ∞) γ := hγ.of_le (by decide)
  let Y (i) := parallelTransportSectionOnIcc G γ h₂ hb (P (e₀ i))
  have hy (i) (t) (ht : t ∈ Icc (0:ℝ) b) : Stationary G γ (Y i) t :=
    ⟨parallelTransportSectionOnIcc_differentiableAt _ _ _ _ _ ht,
     parallelTransportSectionOnIcc_covDerivAlong _ _ _ _ _ ht⟩
  choose B hB hn using fun r => dual_to G (γ r) (fun i => Y i r)
  have hconst := C.along_best p hγ hb hy B hB hn (fun s _ => hd p s (B s) (hn s))
  have he : (fun i => Y i 0) = vec P := funext fun i => parallelTransportSectionOnIcc_initial _ _ _ _ _
  have h₀ := hB 0
  rw [he] at h₀
  have h₁ := hP.move (Transport.step hγ hb)
  rw [← hP.zero_iff hp,← h₁.zero_iff hp,h₀.detect hP.to_matches,← hconst]
  exact ((hB b).detect h₁.to_matches p).symm


end Reference

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end

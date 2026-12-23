import FullKRF.PicComparisonDifference
import FullKRF.PicBarrierTransport

/-! # Constancy along a parallel frame from the zero derivatives of normal tests -/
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

variable [CompactSpace M] [NeZero n]

theorem along_best (C : Reference G) (p : Test)
    (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hb : 0 < b)
    (hV : ∀ i, ∀ r ∈ Icc 0 b, Stationary G γ (V i) r)
    (A : ℝ → Rows) (ha : ∀ r, DualTo G (A r) (γ r) (fun i => V i r))
    (hn : ∀ r, IsNormal G (A r) (γ r))
    (hs : ∀ s ∈ Icc 0 b, HasDerivAt (fun r => C.best (A s) p (γ r)) 0 s) :
    C.best (A b) p (γ b) = C.best (A 0) p (γ 0) := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis G (γ 0)
  obtain ⟨Z,_,dZ,pZ,hZ⟩ := exists_parallel_orthonormal_frame_of_contMDiff G γ
    (N := 2) le_rfl (hγ.of_le (by decide)) hb e he
  have hZ' (i) : ∀ r ∈ Icc 0 b, Stationary G γ (Z i) r := fun r hr =>
    ⟨dZ i r hr,pZ i r hr⟩
  let F := fun r => C.best (A r) p (γ r)
  have hf (s) (hs' : s ∈ Icc 0 b) : HasDerivWithinAt F 0 (Icc 0 b) s := by
    let L := fun i j r => (1+1)*readOne (A s i) (γ r) (Z j r)
    have hL (i j) : HasDerivAt (L i j) 0 s := by
      simpa only [mul_zero] using ((hn s).entry hγ (hZ' j s hs') i).const_mul (1+1)
    refine derivative_of_entries (h := fun r => C.best (A s) p (γ r)) L rfl (hs s hs') hL ?_
    intro r hrr
    have heq (i j) : L i j s = (1+1)*readOne (A r i) (γ r) (Z j r) := by
      unfold L
      rw [ha s,ha r,Stationary.inner_const hγ (hV i) (hZ' j) s hs',
        Stationary.inner_const hγ (hV i) (hZ' j) r hrr]
    simp only [heq]
    exact C.difference (A s) (A r) p (γ r) (Z := fun j => Z j r) (hZ r hrr)
  refine (convex_Icc (0:ℝ) b).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := F) (fun s hs => (hf s hs).differentiableWithinAt) ?_
    (right_mem_Icc.mpr hb.le) (left_mem_Icc.mpr hb.le)
  intro s hs'
  rw [(hf s hs').hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hb s hs')]
  simp


end Reference

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end

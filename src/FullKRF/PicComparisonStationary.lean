import FullKRF.PicComparisonRecord
import FullKRF.PicBarrierAlong

/-! # The matching condition is preserved along stationary frames -/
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

def Matches (C : Reference G) (x : M) (v : Idx → TangentSpace Iₙ x) : Prop :=
  ∃ P : Eₙ ≃ₗ[ℝ] TangentSpace Iₙ x, C.Fits (x := x) P ∧ v = fun i => P (e₀ i)

omit [SigmaCompactSpace M] in
theorem fixed_entry (B : B₄) (hb : metricNabla0S G B = 0)
    (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hV : ∀ i, fixed G γ (V i)) (i : Fin 4 → Idx) :
    ∀ᶠ s in 𝓝 (0:ℝ),
      B (γ s) (fun a => V (i a) s) = B (γ 0) (fun a => V (i a) 0) := by
  let r (s) := B (γ s) (fun a => V (i a) s)
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr hV)
  have hd (t) (ht : t ∈ Metric.ball (0:ℝ) δ) : HasDerivAt r 0 t := by
    have hh := stationary_derivative B hγ (fun a => V (i a)) (fun a => hs ht (i a))
    rw [hb] at hh
    exact hh
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with t ht
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℝ) δ).isPreconnected
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun {x} hx => (hd x hx).deriv) ht (Metric.mem_ball_self hδ)

theorem Matches.near [CompactSpace M] [NeZero n]
    (h : C.Matches (γ 0) (fun i => V i 0)) (hγ : ContMDiff Iᵣ Iₙ ∞ γ)
    (hV : ∀ i, fixed G γ (V i)) :
    ∀ᶠ s in 𝓝 (0:ℝ), C.Matches (γ s) (fun i => V i s) := by
  let : IsManifold Iₙ 1 M := IsManifold.of_le (I := Iₙ) (n := ∞) (by decide)
  let : T2Space (TangentBundle Iₙ M) := inferInstance
  obtain ⟨P,hP,he⟩ := h
  let B := C.coherent.tensor C.null
  have hi : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i j,
      G.inner (γ s) (V i s) (V j s) = G.inner (γ 0) (V i 0) (V j 0) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      Orthogonal.inner_near hγ (hV i) (hV j)
  filter_upwards [hi,eventually_all.mpr (fixed_entry B (C.coherent.parallel C.null) hγ hV)]
    with s hs ht
  have h₀ (i) : V i 0 = P (e₀ i) := congrFun he i
  obtain ⟨Q,hQ,hq⟩ := frame_of_vectors (G := G) (x := γ s) (fun i => V i s)
    (fun i j => by rw [hs,h₀,h₀]; exact hP.1.orth _ _)
  refine ⟨Q,⟨hQ,?_⟩,(funext hq).symm⟩
  have heq : record B (γ s) (fun i => V i s) = record B (γ 0) (fun i => V i 0) :=
    congrArg (Simons.Reaction.entries e₀).leftInverse (funext ht)
  rw [← funext hq,he,record_as B (C.coherent.value C.null _) hQ,
    record_as B (C.coherent.value C.null _) hP.1] at heq
  exact heq.trans hP.2


end Reference

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end

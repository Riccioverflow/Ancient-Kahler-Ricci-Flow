import FullKRF.PicComparisonMinimum
import FullKRF.PicComparisonData
import FullKRF.PicComparisonPathTest

/-! # Tracing the perturbed scalar inequality on horizontal geodesics -/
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

variable [CompactSpace M] [NeZero n]

theorem Matches.direction (hc : RiemannianMetricComplete G)
    {a : Row} {v : Idx → Tx} (hv : C.Matches x v)
    {r : ℝ} (hk : 1 ≤ k)
    (hm : ∀ y : M, ∀ u, C.Matches y u →
      evaluation G a x v - DualSlice.bump k H (probe B f x v + r) ≤
        evaluation G a y u - DualSlice.bump k H (probe B f y u + r))
    (w : Tx) :
    DualSlice.speed k H (probe B f x v + r) *
      (k * (gradient G B f x v w)^2 + second G B f x v w) ≤ acceleration G a x v w := by
  obtain ⟨γ,hγ,hgeo,rfl,hw⟩ := through_geodesic hc w
  change mfderiv Iᵣ Iₙ γ 0 (1:ℝ) = w at hw
  subst w
  choose V he hV using fun i => transport G hγ (v i)
  have h₀ : (fun i => V i 0) = v := funext he
  rw [← h₀] at hv hm ⊢
  exact test_on_path (C := C) (V := V) (H := H) (evaluation G a) (probe B f)
    (acceleration G a (γ 0) (fun i => V i 0) (mfderiv Iᵣ Iₙ γ 0 (1:ℝ)))
    (second G B f (γ 0) (fun i => V i 0) (mfderiv Iᵣ Iₙ γ 0 (1:ℝ)))
    (gradient G B f (γ 0) (fun i => V i 0) (mfderiv Iᵣ Iₙ γ 0 (1:ℝ))) r
    hγ hV hv hk (eval_second a hγ hgeo hV) (probe_second B f r hγ hgeo hV)
    (probe_first B f r hγ hV) hm

theorem Fits.estimate (hc : RiemannianMetricComplete G)
    (hf : C.Fits (x := x) P₀) (p : Test) (r : ℝ) (hk : 1 ≤ k)
    (hm : ∀ y : M, ∀ P : Eₙ ≃ₗ[ℝ] TangentSpace Iₙ y, C.Fits (x := y) P →
      p (back P₀ (operator G x)) - DualSlice.bump k H (probe B f x (fun i => P₀ (e₀ i)) + r) ≤
        p (back P (operator G y)) - DualSlice.bump k H (probe B f y (fun i => P (e₀ i)) + r)) :
    let v := fun i => P₀ (e₀ i)
    DualSlice.speed k H (probe B f x v + r) * (k * energy G B f x v + lap G B f x v) ≤
      -p (C.reaction (back P₀ (operator G x))) := by
  obtain ⟨a,h⟩ := Simons.Reaction.coefficients e₀ p.toLinearMap
  have ha : Represents a p := h
  dsimp only
  rw [← ha.trace hf,energy,lap,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => hf.to_matches.direction hc hk ?_ _
  rintro y _ ⟨P,hP,rfl⟩
  rw [ha.eval hf.1,ha.eval hP.1]
  exact hm _ _ hP

end Reference

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end

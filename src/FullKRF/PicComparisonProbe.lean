import FullKRF.PicComparisonStationary
import FullKRF.PicComparisonJets

/-! # Horizontal derivatives of a linear test on ordered orthonormal frames -/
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

def probe (B : Rows) (f : Fn) (x : M) (v : Idx → TangentSpace Iₙ x) : ℝ :=
  (∑ i, readOne (B i) x (v i)) - f x

def gradient (G : SmoothRiemannianMetric Iₙ M) (B : Rows) (f : Fn) (x : M)
    (v : Idx → TangentSpace Iₙ x) (w : TangentSpace Iₙ x) : ℝ :=
  (∑ i, metricNabla0S G (B i) x (vec2 w (v i))) - mvfderiv (I := Iₙ) (f : M → ℝ) x w

def second (G : SmoothRiemannianMetric Iₙ M) (B : Rows) (f : Fn) (x : M)
    (v : Idx → TangentSpace Iₙ x) (w : TangentSpace Iₙ x) : ℝ :=
  (∑ i, hessOne G (B i) x w (v i)) -
    metricNabla0S G (duSec f f.contMDiff) x (Fin.cons w (fun _ => w))

omit [SigmaCompactSpace M]

theorem scalar_jet (f : Fn) (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hgeo : IsGeodesic (I := Iₙ) G γ) :
    AtSecond (fun s => f (γ s))
      (metricNabla0S G (duSec f f.contMDiff) (γ 0) (Fin.cons v₀ (fun _ => v₀))) := by
  let D := fun s : ℝ => mfderiv Iᵣ Iₙ γ s (1:ℝ)
  have hd : Stationary G γ D 0 := by
    have hv : Coordinates.IsSmoothVariation (I := Iₙ) (fun _ => γ) :=
      ((hγ.of_le (by decide : ((8:ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).comp contMDiff_snd)
    exact ⟨FirstVariation.velocityField_chartRep_differentiableAt (I := Iₙ) (fun _ => γ) hv 0,
      covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two G γ 0
        (hγ.contMDiffAt.of_le (by decide)) (hgeo 0)⟩
  refine ⟨fun s => duSec f f.contMDiff (γ s) (fun _ => D s),?_,
    stationary_derivative (duSec f f.contMDiff) hγ (fun _ => D) (fun _ => hd)⟩
  filter_upwards with s
  rw [duSec_apply,differential1FormFun_apply_eq_mvfderiv]
  exact hasDerivAt_comp_mfderiv_along Iₙ f γ s (f.contMDiff.mdifferentiable (by simp) _)
    (hγ.mdifferentiable (by simp) _)

theorem probe_second (B : Rows) (f : Fn) (r : ℝ)
    (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hgeo : IsGeodesic (I := Iₙ) G γ)
    (hV : ∀ i, fixed G γ (V i)) :
    AtSecond (fun s => probe B f (γ s) (fun i => V i s) + r)
      (second G B f (γ 0) (fun i => V i 0) v₀) := by
  have h := second_sub (sum_second fun i => second_one (B i) hγ hgeo (hV i))
    (scalar_jet f hγ hgeo)
  obtain ⟨d,hd,hd'⟩ := h
  exact ⟨d,hd.mono (fun _ hs => hs.add_const r),hd'⟩

theorem probe_first (B : Rows) (f : Fn) (r : ℝ)
    (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hV : ∀ i, fixed G γ (V i)) :
    HasDerivAt (fun s => probe B f (γ s) (fun i => V i s) + r)
      (gradient G B f (γ 0) (fun i => V i 0) v₀) 0 := by
  unfold probe gradient
  apply HasDerivAt.add_const
  apply HasDerivAt.sub
  · exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ => first_one (B i) hγ (hV i)
  exact hasDerivAt_comp_mfderiv_along Iₙ f γ 0 (f.contMDiff.mdifferentiable (by simp) _)
    (hγ.mdifferentiable (by simp) _)

end Reference

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end

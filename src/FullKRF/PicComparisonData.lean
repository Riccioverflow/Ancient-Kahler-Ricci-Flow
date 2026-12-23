import FullKRF.PicComparisonProbe

/-! # Continuous horizontal energy and trace for tests on the frame bundle -/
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

def energy (G : SmoothRiemannianMetric Iₙ M) (B : Rows) (f : Fn) (x : M)
    (v : Idx → TangentSpace Iₙ x) : ℝ := ∑ i, (gradient G B f x v (v i)) ^ 2

def lap (G : SmoothRiemannianMetric Iₙ M) (B : Rows) (f : Fn) (x : M)
    (v : Idx → TangentSpace Iₙ x) : ℝ := ∑ i, second G B f x v (v i)

omit [SigmaCompactSpace M] [T2Space M] in
theorem observable_probe (B : Rows) (f : Fn) : Observable (n := n) (probe B f) := by
  intro X
  exact (continuous_finsetSum _ (fun i _ => observable_tensor (B i) (fun _ => i) X)).sub
    (f.contMDiff.continuous.comp continuous_fst)

omit [SigmaCompactSpace M]
theorem observable_energy (G : SmoothRiemannianMetric Iₙ M) (B : Rows) (f : Fn) :
    Observable (n := n) (energy G B f) := by
  intro X
  unfold energy gradient
  apply continuous_finsetSum
  intro j _
  refine (Continuous.sub (f := fun q : InChart => ∑ i, metricNabla0S G (B i) q.1
    (vec2 (extendFrame X q.1 (q.2 j)) (extendFrame X q.1 (q.2 i)))) ?_ ?_).pow 2
  · apply continuous_finsetSum
    intro i _
    have he (v : Idx → Eₙ) (x : M) : vec2 (I := Iₙ)
        (extendFrame X x (v j)) (extendFrame X x (v i)) =
        (fun a => extendFrame X x (v (![j,i] a))) := by
      funext a; fin_cases a <;> rfl
    simp only [he]
    exact observable_tensor (metricNabla0S G (B i)) ![j,i] X
  have h := observable_tensor (duSec f f.contMDiff) (fun _ => j) X
  simp only [duSec_apply,differential1FormFun_apply_eq_mvfderiv] at h
  exact h

theorem observable_lap (G : SmoothRiemannianMetric Iₙ M) (B : Rows) (f : Fn) :
    Observable (n := n) (lap G B f) := by
  intro X
  unfold lap second hessOne
  apply continuous_finsetSum
  intro j _
  refine Continuous.sub (f := fun q : InChart => ∑ i,
    metricNabla0S G (metricNabla0S G (B i)) q.1
      (metricTraceInput (I := Iₙ) (extendFrame X q.1 (q.2 j)) (extendFrame X q.1 (q.2 j))
        (fun _ : Fin 1 => extendFrame X q.1 (q.2 i)))) ?_ ?_
  · apply continuous_finsetSum
    intro i _
    have he (v : Idx → Eₙ) (x : M) : metricTraceInput (I := Iₙ)
        (extendFrame X x (v j)) (extendFrame X x (v j)) (fun _ : Fin 1 => extendFrame X x (v i)) =
        (fun a => extendFrame X x (v (![j,j,i] a))) := by
      funext a; fin_cases a <;> rfl
    simp only [he]
    exact observable_tensor (metricNabla0S G (metricNabla0S G (B i))) ![j,j,i] X
  have he {y : M} (w : TangentSpace Iₙ y) : Fin.cons w (fun _ : Fin 1 => w) = fun _ => w := by
    funext a; fin_cases a <;> rfl
  simp only [he]
  exact observable_tensor (metricNabla0S G (duSec f f.contMDiff)) (fun _ => j) X


end Reference

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end

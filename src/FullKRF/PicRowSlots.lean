import FullKRF.PicAgree
import FullKRF.PicRicPair

/-! # Rows of the curvature tensor and all of its iterated covariant derivatives -/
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
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open RicciIdentity.Tensor0S
variable {k : ℕ}
    {B : Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) (k+2)}
    {r : Fin k → TangentSpace (𝓡 n) x}
local notation "TF" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞)

namespace Rows
omit [SigmaCompactSpace M]

section
variable {V : Type*}

def slots (r : Fin k → V) (v w : V) : Fin (k+2) → V :=
  Fin.snoc (Fin.snoc r v) w

theorem slots_cons (r : Fin k → V) (a v w : V) :
    slots (Fin.cons a r) v w = Fin.cons a (slots r v w) := by
  rw [slots,slots,Fin.cons_snoc_eq_snoc_cons,Fin.cons_snoc_eq_snoc_cons]

theorem slots_act (r : Fin k → V) (v w : V) (X : V → V) (B : (Fin (k+2) → V) → ℝ) :
    ∑ i, B (Function.update (slots r v w) i (X (slots r v w i))) =
      (∑ i, B (slots (Function.update r i (X (r i))) v w)) +
      B (slots r (X v) w) + B (slots r v (X w)) := by
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  simp only [slots,Fin.snoc_castSucc,Fin.snoc_last,← Fin.snoc_update,Fin.update_snoc_last]

end

inductive Jet (G : SmoothRiemannianMetric Iₙ M) : ∀ {k : ℕ}, TF (k+2) → Prop where
  | base : Jet G (k := 2) (metricRm04 G)
  | step {k : ℕ} {B : TF (k+2)} : Jet G B → Jet G (metricNabla0S G B)

def row (B : TF (k+2)) {x : M} (r : Fin k → TangentSpace Iₙ x)
    (a b : TangentSpace Iₙ x) := B x (slots r a b)

def space (G : SmoothRiemannianMetric Iₙ M) (x : M) : Submodule ℝ
    (TangentSpace Iₙ x → TangentSpace Iₙ x → ℝ) :=
  Submodule.span ℝ {f | ∃ (k : ℕ) (B : TF (k+2)), Jet G B ∧ ∃ r, f = row B (x := x) r}

theorem Jet.mem (h : Jet G B) (r : Fin k → Tx) : row B (x := x) r ∈ space G x :=
  Submodule.subset_span ⟨k,B,h,r,rfl⟩

theorem Jet.vec (G : SmoothRiemannianMetric Iₙ M) (a b v w : Tx) :
    row (metricRm04 G) (x := x) (vec2 a b) v w = G.inner x w (operator G x a b v) := by
  have hh : slots (vec2 (I := Iₙ) a b) v w = vec4 (I := Iₙ) a b v w := by
    funext i; fin_cases i <;> rfl
  rw [row,hh]
  exact eq_inner_riem G x a b v w

end Rows

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end

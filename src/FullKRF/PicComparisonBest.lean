import FullKRF.PicComparisonZeros

/-! # A fiber maximum allowing an empty set of zero supports -/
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

def values (C : Reference G) (B : Rows) (p : Test) (x : M) : Set ℝ :=
  insert 0 {a | (x,a) ∈ C.scores B p}

def best (C : Reference G) (B : Rows) (p : Test) (x : M) := sSup (C.values B p x)

variable [CompactSpace M] [NeZero n]

theorem values_compact (C : Reference G) (B : Rows) (p : Test) (x : M) :
    IsCompact (C.values B p x) := by
  apply IsCompact.insert
  have hk := (C.scores_compact B p C.compact).inter_right (isClosed_eq continuous_fst
    (continuous_const (y := x)))
  convert hk.image continuous_snd using 1
  ext u
  constructor
  · exact fun hu => ⟨(x,u),⟨hu,rfl⟩,rfl⟩
  rintro ⟨⟨y,r⟩,⟨h,he⟩,rfl⟩
  change y = x at he
  subst y
  exact h

theorem best_nonneg (C : Reference G) (B : Rows) (p : Test) (x : M) :
    0 ≤ C.best B p x :=
  le_csSup (C.values_compact B p x).bddAbove (mem_insert _ _)

theorem ZeroAt.le_best {v : Idx → Tx} (hz : C.ZeroAt x v q) (B : Rows) (p : Test) :
    weight B p x v q ≤ C.best B p x :=
  le_csSup (C.values_compact B p x).bddAbove
    (mem_insert_of_mem 0 (show (x,weight B p x v q) ∈ C.scores B p from ⟨v,q,hz,rfl⟩))

theorem best_cases (C : Reference G) (B : Rows) (p : Test) (x : M) :
    C.best B p x = 0 ∨ ∃ v q, C.ZeroAt x v q ∧ C.best B p x = weight B p x v q :=
  (C.values_compact B p x).sSup_mem (insert_nonempty _ _)

theorem best_le {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ v q, C.ZeroAt x v q → weight B p x v q ≤ r) : C.best B p x ≤ r := by
  rcases C.best_cases B p x with he|⟨v,q,hz,he⟩
  · exact he.le.trans hr
  exact he.le.trans (h v q hz)

theorem upper (C : Reference G) (B : Rows) (p : Test) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : M, ∀ v q, C.ZeroAt x v q → weight B p x v q ≤ R := by
  obtain ⟨R,hR⟩ := (C.scores_compact B p C.compact).exists_bound_of_continuousOn
    continuous_snd.continuousOn
  refine ⟨max R 0,le_max_right _ _,fun x v q hz => ?_⟩
  exact (le_abs_self _).trans ((hR (x,weight B p x v q) ⟨v,q,hz,rfl⟩).trans (le_max_left _ _))


end Reference

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end

import FullKRF.PicComparisonMinimum
import FullKRF.PicComparisonProbe

/-! # Compact observations of zero supports with a fixed dual penalty -/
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

def ZeroAt (C : Reference G) (x : M) (v : Idx → TangentSpace Iₙ x) (q : Test) : Prop :=
  C.Matches x v ∧ q ∈ C.dual ∧ q (record (metricRm04 G) x v) = 0

def pairing (B : Rows) (x : M) (v : Idx → TangentSpace Iₙ x) : ℝ :=
  ∑ i, readOne (B i) x (v i)

def weight (B : Rows) (p : Test) (x : M) (v : Idx → TangentSpace Iₙ x) (q : Test) : ℝ :=
  pairing B x v + penalty std p q - rnk + 1

def scores (C : Reference G) (B : Rows) (p : Test) : Set (M × ℝ) :=
  {z | ∃ v q, C.ZeroAt z.1 v q ∧ z.2 = weight B p z.1 v q}

omit [SigmaCompactSpace M]

theorem scores_compact [CompactSpace M] (C : Reference G) (B : Rows) (p : Test)
    (hn : IsCompact C.dual) : IsCompact (C.scores B p) := by
  let F := fun (x : M) (v : Idx → TangentSpace Iₙ x) =>
    (record (metricRm04 G) x v,x,pairing B x v)
  have hF : Observable (n := n) F := by
    intro X
    exact (observable_record (metricRm04 G) X).prodMk (continuous_fst.prodMk
      (continuous_finsetSum _ (fun i _ => observable_tensor (B i) (fun _ => i) X)))
  let K := (C.observations F) ×ˢ C.dual
  let A := (Curv × M × ℝ) × Test
  let T (w : A) := w.2 w.1.1
  let U (w : A) := (w.1.2.1, w.1.2.2 + penalty std p w.2 - rnk + 1)
  have hT : Continuous T := continuous_snd.clm_apply continuous_fst.fst
  have hU : Continuous U := by
    exact continuous_fst.snd.fst.prodMk (((continuous_fst.snd.snd.add
      ((penalty_cont std p).comp continuous_snd)).sub continuous_const).add continuous_const)
  have hK : IsCompact (K ∩ {w | T w = 0}) :=
    ((C.observations_compact hF).prod hn).inter_right (isClosed_eq hT continuous_const)
  convert hK.image hU using 1
  ext z
  constructor
  · rintro ⟨v,q,⟨⟨P,hP,rfl⟩,hq,he⟩,hz⟩
    exact ⟨(F z.1 (vec P),q),⟨⟨⟨z.1,P,hP,rfl⟩,hq⟩,he⟩,Prod.ext rfl hz.symm⟩
  rintro ⟨⟨_,q⟩,⟨⟨⟨x,P,hP,rfl⟩,hq⟩,he⟩,rfl⟩
  exact ⟨vec P,q,⟨⟨P,hP,rfl⟩,hq,he⟩,rfl⟩


end Reference

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end

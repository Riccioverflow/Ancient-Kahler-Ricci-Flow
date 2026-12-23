import FullKRF.PicRowAction
import FullKRF.AxisNormalizer

/-! # The skew normalizer of the curvature rows contains every curvature endomorphism -/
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


open ComplexStructure
omit [SigmaCompactSpace M]

local notation "Lₓ" => Module.End ℝ Tx

def lifts (G : SmoothRiemannianMetric Iₙ M) (x : M) :
    Submodule ℝ (Module.End ℝ (TangentSpace Iₙ x)) where
  carrier := {A | (fun z w => G.inner x w (A z)) ∈ space G x}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq,LinearMap.zero_apply,map_zero]
    exact (space G x).zero_mem
  add_mem' := by
    intro A B ha hb
    simp only [Set.mem_ofPred_eq,LinearMap.add_apply,map_add]
    exact (space G x).add_mem ha hb
  smul_mem' := by
    intro c A ha
    simp only [Set.mem_ofPred_eq,LinearMap.smul_apply,map_smul]
    exact (space G x).smul_mem c ha

def algebra (G : SmoothRiemannianMetric Iₙ M) (x : M) :=
  normalPart (G.inner x).toBilinForm (lifts G x)

theorem generator (G : SmoothRiemannianMetric Iₙ M) (x : M) (p q : TangentSpace Iₙ x) :
    operator G x p q ∈ algebra G x := by
  refine ⟨?_,CurvatureTrace.skew G x p q,?_⟩
  · change (fun z w => G.inner x w (operator G x p q z)) ∈ space G x
    simp only [← Jet.vec]
    exact (Jet.base (G := G)).mem _
  intro A ha
  let D := operator G x p q
  let f := fun z w => G.inner x w (A z)
  have he : (fun z w => G.inner x w ((D*A-A*D) z)) = -act D f := by
    funext z w
    have hh : G.inner x (D w) (A z) = -G.inner x w (D (A z)) :=
      CurvatureTrace.skew G x p q w (A z)
    simp only [LinearMap.sub_apply,mul_apply_eq_comp,map_sub,Pi.neg_apply,act,f,hh]
    ring
  change (fun z w => G.inner x w ((D*A-A*D) z)) ∈ space G x
  rw [he]
  exact (space G x).neg_mem (act_mem (f := f) ha p q)

theorem closed {A B : Lₓ} (ha : A ∈ algebra G x) (hb : B ∈ algebra G x) :
    A * B - B * A ∈ algebra G x :=
  normalPart_closed _ _ ha hb

end Rows

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end

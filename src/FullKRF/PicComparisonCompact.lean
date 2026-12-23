import FullKRF.PicComparisonRecord
import FullKRF.PicComparisonRigidity

/-! # Compact curvature family in the frames adapted to the comparison field -/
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

def observations (C : Reference G) (f : ∀ x : M, (Idx → TangentSpace Iₙ x) → Y) : Set Y :=
  {z | ∃ x : M, ∃ P : Eₙ ≃ₗ[ℝ] TangentSpace Iₙ x, C.Fits (x := x) P ∧
    z = f x (fun i => P (e₀ i))}

variable [CompactSpace M]
omit [SigmaCompactSpace M]

theorem observations_compact (C : Reference G)
    {f : ∀ x : M, (Idx → TangentSpace Iₙ x) → Y} (hf : Observable (n := n) f) :
    IsCompact (C.observations f) := by
  let : IsManifold Iₙ 1 M := IsManifold.of_le (I := Iₙ) (n := ∞) (by decide)
  let : T2Space (TangentBundle Iₙ M) := inferInstance
  let B := C.coherent.tensor C.null
  let F := fun (x : M) (v : Idx → TangentSpace Iₙ x) => (record B x v,f x v)
  have hF : Observable (n := n) F := fun X => (observable_record B X).prodMk (hf X)
  have hk := (hF.compact C.null).inter_right (isClosed_eq
    (continuous_fst (X := Curv) (Y := Y)) (continuous_const (y := C.model)))
  convert hk.image continuous_snd using 1
  ext z
  constructor
  · rintro ⟨x,P,hP,rfl⟩
    refine ⟨_,⟨⟨x,P,hP.1,rfl⟩,?_⟩,rfl⟩
    exact (record_as B (C.coherent.value C.null x) hP.1).trans hP.2
  rintro ⟨_,⟨⟨x,P,hP,rfl⟩,he⟩,rfl⟩
  exact ⟨x,P,⟨hP,(record_as B (C.coherent.value C.null x) hP).symm.trans he⟩,rfl⟩

theorem compact_family (C : Reference G) : IsCompact C.family := by
  have h : C.family = C.observations (record (metricRm04 G)) := by
    ext T
    constructor
    · rintro ⟨x,P,hP,rfl⟩
      exact ⟨x,P,hP,(record_curvature hP.1).symm⟩
    rintro ⟨x,P,hP,rfl⟩
    exact ⟨x,P,hP,record_curvature hP.1⟩
  rw [h]
  exact C.observations_compact (observable_record _)

end Reference

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end

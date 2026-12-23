import FullKRF.PicComparisonEquation
import FullKRF.PicComparisonRepresentative
import FullKRF.SimonsQEntries
import FullKRF.DualDistance

/-! # A fixed model tensor and the frames carrying it to the parallel field -/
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

structure Reference (G : SmoothRiemannianMetric Iₙ M) where
  rate : ℝ
  positive : 0 < rate
  einstein : TwoPlanes.Einstein G rate
  pic : ∀ x, PIC2 (paperRm G x)
  null : ParallelNull G
  D : ∀ x : M, Operator (TangentSpace Iₙ x)
  coherent : Coherent G D
  affine : ∀ x, operator G x - D x ∈ Einstein.directions (orbitAt G x)
  model : Curv
  origin : ∃ x : M, ∃ P : Eₙ ≃ₗ[ℝ] TangentSpace Iₙ x, IsFrame G (x := x) P ∧ back P (D x) = model

namespace Reference
variable {C : Reference G}

def Fits (C : Reference G) {x : M} (P : Eₙ ≃ₗ[ℝ] TangentSpace Iₙ x) : Prop :=
  IsFrame G (x := x) P ∧ back P (C.D x) = C.model

abbrev algebra (C : Reference G) := CurvatureTrace.span C.model
abbrev dual (C : Reference G) := base (tests C.algebra e₀) C.model
abbrev reaction (C : Reference G) := field e₀ C.algebra C.rate

omit [SigmaCompactSpace M] in
theorem Fits.move (h : C.Fits (x := x) P₀) (ha : Transport G (p := x) (q := y) A) :
    C.Fits (x := y) (P₀.trans A) := by
  refine ⟨h.1.move C.null ha,?_⟩
  rw [back_trans,C.coherent ha,h.2]

omit [SigmaCompactSpace M] in
theorem metric (C : Reference G) :
    Simons.Curvature soV C.model ∧
      Simons.ric e₀ C.model = C.rate • (1 : Module.End ℝ Eₙ) := by
  obtain ⟨y,P,hP,hq⟩ := C.origin
  rw [← hq]
  exact hP.representative C.null C.einstein (C.affine y)

omit [SigmaCompactSpace M] in
theorem model_curvature (C : Reference G) :
    Simons.Curvature C.algebra C.model := span_curvature C.metric.1

theorem Fits.fixed [CompactSpace M] [NeZero n]
    (h : C.Fits (x := x) P₀) (a b : Eₙ) :
    Fixes C.model (back P₀ (operator G x) a b) := by
  rw [← h.2]
  exact C.coherent.frame_fixes (x := x) C.null P₀ a b

end Reference

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end

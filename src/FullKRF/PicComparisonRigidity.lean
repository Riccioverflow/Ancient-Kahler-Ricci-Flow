import FullKRF.PicComparisonStrict
import FullKRF.SimonsQRigid

/-! # From the horizontal minimum and propagation principles to parallel curvature -/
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

open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open TensorNabla KahlerIdentities Symmetry

def family (C : Reference G) : Set Curv :=
  {T | ∃ x : M, ∃ P : Eₙ ≃ₗ[ℝ] TangentSpace Iₙ x, C.Fits (x := x) P ∧
    T = back P (operator G x)}

def AtMinimum (C : Reference G) : Prop :=
  ∀ T ∈ C.family, ∀ p ∈ C.dual, (∀ R ∈ C.family, p T ≤ p R) → 0 ≤ -p (C.reaction T)

variable [CompactSpace M] [NeZero n]

theorem Fits.rigid (hf : C.Fits (x := x) P₀) (hK : IsCompact C.family)
    (hm : C.AtMinimum) (hz : C.CarriesZeros) : operator G x = C.D x := by
  apply (back P₀).injective
  rw [hf.2]
  refine Simons.Reaction.rigid hK C.system C.model_curvature C.order_unit C.invariant
    C.metric.2 C.positive ?_ ?_ ?_ ?_ hm _ ⟨x,P₀,hf,rfl⟩
  · rintro _ ⟨y,P,hP,rfl⟩
    exact hP.curvature
  · rintro _ ⟨y,P,hP,rfl⟩
    exact hP.1.ricci C.einstein
  · rintro _ ⟨y,P,hP,rfl⟩
    exact hP.fixed
  rintro _ ⟨y,P,hP,rfl⟩ p hp
  exact strict_of_transport hz hP hp

theorem parallel [ConnectedSpace M] (hc : RiemannianMetricComplete G)
    (hK : IsCompact C.family) (hm : C.AtMinimum) (hz : C.CarriesZeros) :
    ParallelCurvature G := by
  let : IsManifold Iₙ 1 M := IsManifold.of_le (I := Iₙ) (n := ∞) (by decide)
  let : T2Space (TangentBundle Iₙ M) := inferInstance
  have h : metricRm04 G = C.coherent.tensor C.null := by
    apply DFunLike.ext
    intro y
    obtain ⟨P,hP⟩ := C.exists_fits hc y
    ext z
    have eq : z = vec4 (I := Iₙ) (z 0) (z 1) (z 2) (z 3) := by
      funext i; fin_cases i <;> rfl
    rw [eq,C.coherent.value,← hP.rigid hK hm hz,metricRm04_apply]
    exact (eq_inner_riem G y (z 0) (z 1) (z 2) (z 3)).trans (G.symm _ _ _)
  have hd : metricNabla0S G (metricRm04 G) = 0 := by
    rw [h,C.coherent.parallel C.null]
  intro y
  exact DFunLike.congr_fun hd y

end Reference

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end

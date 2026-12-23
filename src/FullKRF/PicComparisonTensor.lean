import FullKRF.PicComparisonForm
import FullKRF.PicComparisonSmooth

/-! # Smooth covariant tensor represented by the comparison operators -/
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

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open DifferentialGeometry.Geometry.Connection.MetricTrace
open TensorNabla TensorNabla.Regularity KahlerIdentities
local notation "B₄" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 4

variable [T2Space (TangentBundle (𝓡 n) M)]

def Coherent.tensor (hd : Coherent G D) (hp : ParallelNull G) : B₄ := by
  let B := bundleForm G D
  refine ⟨B,?_⟩
  let b := Module.finBasis ℝ Eₙ
  refine (contMDiff_multilinearSection_iff_coord (TangentSpace Iₙ) ∞ b B).mpr ?_
  intro σ x₀
  let e := trivializationAt Eₙ (TangentSpace Iₙ : M → Type _) x₀
  have hx : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let W (i : Fin 4) := tangentConstInChart (I := Iₙ) x₀ (b (σ i))
  have hW (i : Fin 4) : ∀ᶠ p in 𝓝 x₀, ContMDiffAt Iₙ (𝓡 n).tangent ∞ (T% (W i)) p := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with p hp
    have hc := tangentConstInChart_contMDiffOn_baseSet (n := ∞) (I := Iₙ) x₀ (b (σ i))
    exact hc.contMDiffAt (e.open_baseSet.mem_nhds hp)
  choose V hV using fun i => Flat.localize (hW i)
  refine (hd.smooth hp (V 0) (V 1) (V 2) (V 3) x₀).congr_of_eventuallyEq ?_
  filter_upwards [eventually_all.mpr hV] with p hp
  rw [continuousMultilinearMap_basis_repr]
  change (tensor0SSpaceFiberContinuousLinearEquiv (I := Iₙ) 4 p (B p)).compContinuousLinearMap
    (fun _ : Fin 4 => e.symmL ℝ p) (fun a => b (σ a)) = _
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    tensor0SSpaceFiberContinuousLinearEquiv_apply_apply]
  change B p (fun i => W i p) = G.inner p (D p (V 0 p) (V 1 p) (V 2 p)) (V 3 p)
  rw [show (fun i => W i p) = fun i => V i p from (funext hp).symm]
  rfl

omit [SigmaCompactSpace M] in
theorem Coherent.value (hd : Coherent G D) (hp : ParallelNull G) (x : M)
    (z : Fin 4 → TangentSpace Iₙ x) :
    hd.tensor hp x z = G.inner x (D x (z 0) (z 1) (z 2)) (z 3) := rfl

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end

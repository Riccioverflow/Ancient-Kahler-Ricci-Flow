import FullKRF.AxisFive
import FullKRF.PicTangentRow
import FullKRF.PicTwist
import FullKRF.PicStrict

/-! # Positive sectional curvature excludes complex null planes in real dimension five -/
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

open ComplexStructure
theorem strict_of_positive_five [CompactSpace M] (hp : ParallelNull G) (hr : AllNullRows G)
    (hw : ∀ y, PIC2 (paperRm G y)) (ha : HasPositiveSectionalCurvature G)
    (hd : n = 5) : StrictPIC2 G := by
  let : NeZero n := ⟨by omega⟩
  intro x u v hb
  by_contra! hn
  have hz := hn.antisymm (sec_nonneg (hw x) u v)
  have hs := positive_rows hw ha x
  have hq := (paired_iff hs.alg).mpr (hr x u v hz)
  have h : ComplexStructure.Action (G.inner x).toBilinForm (paperRm G x)
      (operator G x) u v := by
    refine ⟨hs,G.pos x,G.symm x,?_,?_,hq,tangent_row hp hr hz,hb.injective hs hq⟩
    · intro a b z w
      rw [hs.alg.pair_swap z w,hs.alg.anti_last a b z w,paperRm,eq_inner_riem,neg_neg]
      rfl
    intro a
    apply LinearMap.ext
    intro z
    rw [LinearMap.zero_apply]
    by_contra hn
    have hw := G.pos x _ hn
    have hh := LinearMap.congr_fun (anti G x a a) z
    rw [LinearMap.neg_apply] at hh
    have he := congrArg (G.inner x (operator G x a a z)) hh
    rw [map_neg] at he
    linarith only [hw,he]
  obtain ⟨e,he⟩ := exists_orthonormal_basis G x
  apply h.not_five e he
  change rnk = 5
  rwa [finrank_euclideanSpace_fin]

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end

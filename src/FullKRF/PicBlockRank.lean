import FullKRF.PicBlockNatural
import KRFRank.ProjectionRank

/-! # Positive constant ranks from a nonzero eigenvector at one point -/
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
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation
variable {γ : ℝ → M} {U V : ∀ t, TangentSpace (𝓡 n) (γ t)}
    {D : TangentReflection G}

namespace Reflects

theorem between [ConnectedSpace M] [NeZero n] (h : Reflects G D)
    (hc : RiemannianMetricComplete G) (x y : M) (c : ℝ) :
    ∃ A : Eₙ ≃ₗ[ℝ] Eₙ, ∀ w : Eₙ, D.project c y (A w) = A (D.project c x w) := by
  obtain ⟨γ,hγ,h₀,h₁⟩ := join_points hc x y
  subst x
  subst y
  let A := parallelTransportLinearEquivOnIcc G γ (hγ.of_le (by decide)) zero_lt_one
  let B : Eₙ ≃ₗ[ℝ] Eₙ := A
  refine ⟨B,fun w => ?_⟩
  have he : D.linear (γ 1) (B w) = B (D.linear (γ 0) w) := h.move hγ zero_lt_one w
  rw [TangentReflection.project_apply,TangentReflection.project_apply,
    he,map_smul,map_add,map_smul]

theorem rank [ConnectedSpace M] [NeZero n] (h : Reflects G D)
    (hc : RiemannianMetricComplete G) {c : ℝ} (hs : c*c = 1)
    {v : Tx} (hv : v ≠ 0) (hp : D.reflect x v = c • v) :
    ∃ k : ℕ, 0 < k ∧ D.HasRank c k := by
  let P := (D.project c x).toLinearMap
  let W := LinearMap.range P
  let k := Module.finrank ℝ W
  have hk : 0 < k := by
    have hm : (v : Eₙ) ∈ W := ⟨v,D.project_eq hs hp⟩
    let z : W := ⟨v,hm⟩
    have hz : z ≠ 0 := fun he => hv (congrArg Subtype.val he)
    let : Nontrivial W := ⟨z,0,hz⟩
    exact Module.finrank_pos
  let e : W ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin])
  refine ⟨k,hk,fun y => ?_⟩
  obtain ⟨A,hA⟩ := h.between hc x y c
  let U := e.toLinearMap.comp (P.rangeRestrict.comp A.symm.toLinearMap)
  let V := A.toLinearMap.comp (W.subtype.comp e.symm.toLinearMap)
  refine ⟨U.toContinuousLinearMap,V.toContinuousLinearMap,?_,?_⟩
  · intro z
    change e (P.rangeRestrict (A.symm (A (e.symm z)))) = z
    rw [A.symm_apply_apply]
    have he (w : W) : P.rangeRestrict w = w := by
      obtain ⟨_,q,rfl⟩ := w
      exact Subtype.ext (D.project_project h.orth hs x q)
    rw [he,e.apply_symm_apply]
  intro w
  change A ((e.symm (e (P.rangeRestrict (A.symm w)))).val) = D.project c y w
  rw [e.symm_apply_apply]
  change A (D.project c x (A.symm w)) = _
  rw [← hA,A.apply_symm_apply]

end Reflects

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end

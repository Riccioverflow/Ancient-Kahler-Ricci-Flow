import KRFRank.SignedFrame
import KRFRank.MetricBasis

/-! # Orthonormal families in the image of a linear embedding -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
variable {J : TangentJ (𝓡 n) M}

open TwoPlanes DifferentialGeometry.Geometry.Operator
open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n

local notation "Rk" => Module.finrank ℝ Eu

local notation "TM" => TangentBundle I₁ M
local notation "Tw" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; Eu, Tw⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Geodesic.Equation
open TensorNabla TensorNabla.Regularity

variable {A : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M} {θ σ a b t r : ℝ} {x p q : M}
    {u v : TangentSpace (𝓡 n) x} {hk : IsKahler G J} {h : StrictShrinker G J f}


variable {ι : Type} [Fintype ι] [DecidableEq ι] {δ : ℝ}
  {e : ι → TangentSpace (𝓡 n) x}


omit [T2Space M] in
theorem orthogonal_family (G : SmoothRiemannianMetric I₁ M) {U : Type*}
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] (L : U →ₗ[ℝ] Tw x)
    (hl : Function.Injective L) :
    ∃ d : Fin (Module.finrank ℝ U) → U,
      ∀ i j, G.inner x (L (d i)) (L (d j)) = if i = j then 1 else 0 := by
  let B : U →ₗ[ℝ] U →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun v w => G.inner x (L v) (L w))
    (fun a b c => by rw [G.symm x _ (L c),map_add,map_add,G.symm x (L c),G.symm x (L c)])
    (fun r a b => by rw [G.symm x _ (L b),map_smul,map_smul,G.symm x (L b)])
    (fun a b c => by rw [map_add,map_add])
    (fun r a b => by rw [map_smul,map_smul])
  exact metric_basis B (fun v w => G.symm x (L v) (L w))
    (fun v hv => G.pos x (L v) (fun hz => hv (hl (hz.trans (map_zero L).symm))))

omit [T2Space M] in
theorem signed_subspace (hx : x ∈ fixedComponent A p)
    (U : Submodule ℝ (returnSpace A x))
    (hs : ∀ v ∈ U, 0 ≤ σ * hessFun G f x (v : Tw x) (v : Tw x)) :
    ∃ d : Fin (Module.finrank ℝ U) → Tw x, SignedFrame G f A p σ 0 x d := by
  let L := (returnSpace A x).subtype.comp U.subtype
  have hl : Function.Injective L := Subtype.val_injective.comp Subtype.val_injective
  obtain ⟨d,hd⟩ := orthogonal_family G L hl
  refine ⟨fun i => L (d i),hx,fun i => (d i).val.property,hd,fun c _ => ?_⟩
  let w := ∑ i, c i • d i
  have hw : combination (fun i => L (d i)) c = L w := by
    simp only [combination,w,map_sum,map_smul]
  rw [hw]
  exact hs w.val w.property

end Soliton
end AncientKRF
end

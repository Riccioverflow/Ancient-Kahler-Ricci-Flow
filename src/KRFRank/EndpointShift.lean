import KRFRank.FrameEndpoint

/-! # The Hessian maps the fixed tangent space into a single weight space at either end -/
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

variable [CompactSpace M]

open EntropyRigidity
variable [NeZero n]


theorem FastSlice.endpoint_shift (H : FastSlice h p q r)
    (hx : gradFun G f x = 0) (hσ : (σ = 1 ∧ f x = f p) ∨ (σ = -1 ∧ f x = f q))
    (hv : v ∈ returnSpace (action h.kahler f (2*Real.pi/r)) x) :
    Newton.shift G x v ∈ weightSpace G x (σ*r) := by
  obtain ⟨d,a,hd,ha⟩ := weight_basis h.kahler h.positive x
  rw [← orth_coordinates d hd v,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul,Newton.shift_weight (ha i)]
  by_cases he : a i = 0
  · rw [he,zero_smul,smul_zero]
    exact Submodule.zero_mem _
  by_cases hc : Real.cos (a i * (2*Real.pi/r)) = 1
  · have hi : G.inner x (d i) (d i) = 1 := by simp [hd]
    have hb := le_antisymm (H.bound _ _ _ (unit_nonzero hi) (ha i)) (speed_bound H.pos he hc)
    have hs := (ha i).endpoint_signs hi h.soliton h.kahler hx
    have hw : σ*r = a i := by
      rcases hσ with ⟨rfl,hl⟩|⟨rfl,hl⟩
      · rw [one_mul,← hb,abs_of_nonneg (hs.1 (fun y => hl.trans_le (H.range y).1))]
      rw [neg_one_mul,← hb,abs_of_nonpos (hs.2 (fun y => (H.range y).2.trans_eq hl.symm)),neg_neg]
    rw [hw]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (weight_mem.mpr (ha i)))
  have hz := (ha i).orthogonal_return (hk := h.kahler) (v := v) h.soliton hx
    (mem_returnSpace.mp hv) hc
  rw [G.symm,hz,zero_smul]
  exact Submodule.zero_mem _

end Soliton
end AncientKRF
end

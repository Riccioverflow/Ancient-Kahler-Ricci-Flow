import KRFRank.FastOscillation

/-! # Every critical value is strictly inside the trace bound -/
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


variable [ConnectedSpace M]

theorem FastSlice.critical_radius (H : FastSlice h p q r) (hx : gradFun G f x = 0) :
    |(n : ℝ)/2 - f x| < n*r := by
  obtain ⟨a,v,hv,hw,_,ha⟩ := H.slower hx
  obtain ⟨d,b,hd,hb⟩ := weight_basis h.kahler h.positive x
  have hn : Nontrivial (weightSpace G x a) :=
    ⟨⟨⟨v,weight_mem.mpr hw⟩,0,fun he => unit_nonzero hv (congrArg Subtype.val he)⟩⟩
  have hc : 0 < (Finset.univ.filter (fun i => b i = a)).card := by
    rw [weight_count hd hb]
    exact Module.finrank_pos
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hc
  have hs : ∑ j, |b j| < ∑ _j : Fin Rk, r := by
    apply Finset.sum_lt_sum
    · intro j _
      exact H.bound _ _ _ (unit_nonzero ((hd j j).trans (ite_eq_left rfl))) (hb j)
    exact ⟨i,Finset.mem_univ _,by rw [(Finset.mem_filter.mp hi).2]; exact ha⟩
  rw [← critical_scalar h.normalized hx,weight_trace hd hb]
  have hdim : (Rk : ℝ) = n := by rw [finrank_euclideanSpace_fin]
  rw [hdim,sub_sub_cancel]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hdim] at hs
  exact (Finset.abs_sum_le_sum_abs _ _).trans_lt hs

end Soliton
end AncientKRF
end

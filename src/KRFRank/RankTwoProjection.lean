import KRFRank.WeightPair
import KRFRank.TurnSplit

/-! # Splitting a rank-two Hessian into its kernel and its nonzero eigenspace -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open EntropyRigidity TwoPlanes

local notation "Eu" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓡 4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {J : TangentJ (𝓡 4) M}
  {f : C^∞⟮𝓡 4,M;ℝ⟯} {p : M} {a b : ℝ}
  {e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)}

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {σ : ℝ}

theorem WeightPair.rank_two_projection (h : WeightPair g p a 0) (ha : a ≠ 0) :
    ∃ P : Eu →L[ℝ] Eu, (∀ u, P (P u) = P u) ∧ (∀ u, Weight g p (P u) 0) ∧
      ∀ v : Eu, P v = 0 → Weight g p v a := by
  let R : Eu →L[ℝ] Eu := ricciSharp g p
  let P := a⁻¹ • (R - (1/2 - a) • ContinuousLinearMap.id ℝ Eu)
  have he (v : Eu) : P v = a⁻¹ • (R v - (1/2 - a) • v) := rfl
  have hz (v : Eu) : Weight g p (P v) 0 := by
    have ho (u : TangentSpace I₄ p) (hu : Weight g p u a) : g.inner p (P v) u = 0 := by
      have hh : g.inner p (R v) u = (1/2 - a) * g.inner p v u := by
        change g.inner p (ricciSharp g p v) u = _
        rw [inner_ricciSharp,ricciTensor_symm,← inner_ricciSharp,hu,map_smul,smul_apply,
          smul_eq_mul,g.symm p u v]
      rw [he,map_smul,smul_apply,map_sub,sub_apply,hh,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,sub_self,
        mul_zero]
    obtain ⟨e,hw|hw⟩ := h
    · apply hw.of_components
      intro i hi
      have h₁ := hw.eigen i
      split_ifs at h₁ ⊢
      · exact (hi (ho _ h₁)).elim
      rfl
    apply hw.of_components
    intro i hi
    have h₁ := hw.eigen i
    split_ifs at h₁ ⊢
    · rfl
    exact (hi (ho _ h₁)).elim
  refine ⟨P,fun v => ?_,hz,fun v hv => ?_⟩
  · have hp : R (P v) = (1/2 - (0:ℝ)) • P v := hz v
    rw [he (P v),hp,← sub_smul,sub_zero,sub_sub_cancel,inv_smul_smul₀ ha]
  rw [he] at hv
  exact sub_eq_zero.mp ((smul_eq_zero.mp hv).resolve_left (inv_ne_zero ha))

end AncientKRF.Soliton
end

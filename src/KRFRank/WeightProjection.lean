import KRFRank.TurnSplit
import KRFRank.GradientDerivative
import KRFRank.RotationDescent

/-! # Projection onto the critical directions and positivity on its kernel -/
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

theorem WeightFrame.coord (h : WeightFrame g p e a b) (v : TangentSpace I₄ p) (i : Fin 4) :
    g.inner p (e i) v = e.repr v i := by
  conv_lhs => arg 2; rw [← e.sum_repr v]
  simp only [map_sum,map_smul,smul_eq_mul,h.orth]
  simp

theorem WeightFrame.hess_sum (h : WeightFrame g p e a b) (hs : gradientRicciSoliton g f 1)
    (σ : ℝ) (v : TangentSpace I₄ p) :
    hessFun g (signed σ f) p v v =
      ∑ i, σ * rate a b i * (e.repr v i)^2 := by
  have he (i) : hessFun g f p v (e i) = rate a b i * e.repr v i := by
    have h₁ := hs p (e i) v
    rw [← inner_ricciSharp,h.eigen,map_smul,smul_apply,smul_eq_mul,h.coord,
      hessFun_symm_of_boundaryless g f.contMDiff p (e i) v] at h₁
    unfold rate
    linarith only [h₁]
  rw [signed_hess]
  conv_lhs => arg 2; arg 2; rw [← e.sum_repr v]
  simp only [map_sum,map_smul,smul_eq_mul,he,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem WeightFrame.projection (h : WeightFrame g p e a b)
    (hs : gradientRicciSoliton g f 1) (hn : σ ≠ 0) (ha : 0 ≤ σ*a) (hb : 0 ≤ σ*b) :
    ∃ P : Eu →L[ℝ] Eu, (∀ u, P (P u) = P u) ∧ (∀ u, Weight g p (P u) 0) ∧
      ∀ v : Eu, P v = 0 → v ≠ 0 → 0 < hessFun g (signed σ f) p v v := by
  let B : Module.Basis (Fin 4) ℝ Eu := e
  let P := (B.constr ℝ (fun i => if rate a b i = 0 then B i else 0)).toContinuousLinearMap
  have hP (i : Fin 4) : P (e i) = if rate a b i = 0 then (e i : Eu) else 0 := by
    change B.constr ℝ _ (B i) = _
    rw [Module.Basis.constr_basis]
    rfl
  have hc (v : Eu) (i : Fin 4) :
      g.inner p (e i) (P v) = if rate a b i = 0 then g.inner p (e i) v else 0 := by
    rw [← B.sum_repr v]
    have hi (j) : g.inner p (e i) (P (B j)) =
        if i = j then (if rate a b i = 0 then 1 else 0) else 0 := by
      rw [show P (B j) = _ from hP j]
      by_cases he : i = j
      · subst j
        simp only [ite_true]
        split <;> simp [h.orth]
      split <;> simp [h.orth,he]
    have he (j) : g.inner p (e i) (B j) = if i = j then 1 else 0 := h.orth i j
    simp only [map_sum,map_smul,smul_eq_mul,hi,he]
    simp [mul_ite]
  refine ⟨P,fun u => ?_,fun u => ?_,fun v hv hv' => ?_⟩
  · apply B.repr.injective
    ext i
    change e.repr (P (P u)) i = e.repr (P u) i
    rw [← h.coord,← h.coord,hc,hc]
    split <;> rfl
  · apply h.of_components
    intro i hi
    rw [g.symm,hc] at hi
    by_contra hn'
    exact hi (ite_eq_right hn')
  rw [h.hess_sum hs]
  have hr (i) : 0 ≤ σ * rate a b i := by unfold rate; split <;> assumption
  apply Finset.sum_pos'
  · exact fun i _ => mul_nonneg (hr i) (sq_nonneg _)
  have he : ∃ i, e.repr v i ≠ 0 := by
    by_contra! hz
    exact hv' ((e.sum_repr v).symm.trans (by simp [hz]))
  obtain ⟨i,hi⟩ := he
  have hh : rate a b i ≠ 0 := by
    intro hz
    have h₁ := hc v i
    rw [hv,map_zero,ite_eq_left hz,h.coord] at h₁
    exact hi h₁.symm
  exact ⟨i,Finset.mem_univ i,mul_pos (lt_of_le_of_ne' (hr i) (mul_ne_zero hn hh)) (sq_pos_of_ne_zero hi)⟩

end AncientKRF.Soliton
end

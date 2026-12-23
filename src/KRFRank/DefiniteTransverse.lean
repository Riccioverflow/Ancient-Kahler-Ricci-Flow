import KRFRank.TransverseJet
import KRFRank.RankTwoProjection
import KRFRank.WeightKernel
import KRFRank.PairBasis

/-! # Positivity of both second variations normal to a critical curve -/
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
variable {A : Eu → M}

theorem RadialChart.critical_pair (h : RadialChart g p A) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hb : ∀ x, BKAt g J x)
    (hp : gradFun g f p = 0) (hz : hessianProduct g p = 0) :
    gradFun g (negProduct g) p = 0 ∧ gradFun g (sqField g f) p = 0 := by
  obtain ⟨e,a,b,he⟩ := weight_frame hk (hb p) finrank_euclideanSpace_fin
  have hw : ∃ w : TangentSpace I₄ p, Weight g p w 0 ∧ g.inner p w w = 1 := by
    rw [he.pair.product] at hz
    rcases mul_eq_zero.mp hz with hh|rfl
    · have ha := (mul_eq_zero.mp hh).resolve_left (by norm_num)
      subst a
      exact ⟨e 0,by simpa using he.eigen 0,by simp [he.orth]⟩
    exact ⟨e 2,by simpa using he.eigen 2,by simp [he.orth]⟩
  obtain ⟨w,hw,hu⟩ := hw
  have hext (z : TangentSpace I₄ p) (hh : ∀ i, g.inner p z (e i) = 0) : z = 0 := by
    apply inner_ext_at g p
    intro u
    rw [map_zero]
    conv_lhs => arg 2; rw [← e.sum_repr u]
    simp only [map_sum,map_smul,smul_eq_mul,hh,mul_zero,Finset.sum_const_zero]
    rfl
  exact ⟨hext _ fun i => (h.minus_jet hk hs hb hp hz (he.eigen i) hw hu).1,
    hext _ fun i => (h.square_jet hk hs hp (he.eigen i)).1⟩

theorem RadialChart.transverse (h : RadialChart g p A) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hb : ∀ x, BKAt g J x)
    (hpos : PositiveSections g) (hp : gradFun g f p = 0)
    (hpair : WeightPair g p a 0) (ha : a ≠ 0) {v : Eu} (hv : Weight g p v a) (hn : v ≠ 0) :
    0 < hessFun g (negProduct g) p v v ∧ 0 < hessFun g (sqField g f) p v v := by
  have hz : hessianProduct g p = 0 := by rw [hpair.product,mul_zero]
  have ht : 2 - metricScalarAt g p = 2*a := by
    obtain ⟨e,he|he⟩ := hpair <;> rw [he.trace] <;> ring
  obtain ⟨_,w,_,_,hw,hu⟩ := hpair.vectors
  have hsq := sq_pos_of_ne_zero ha
  refine ⟨?_,by rw [(h.square_jet hk hs hp hv).2]; exact mul_pos (by positivity) (g.pos _ v hn)⟩
  obtain ⟨l,hl,hl'⟩ := unit_scale (x := p) (v := v) hn g
  have hlw : Weight g p (l • v) a := by
    unfold Weight at hv ⊢
    rw [map_smul,hv,smul_comm]
  have h₁ := hpos _ _ _ hu hl' (hw.orthogonal hlw ha.symm)
  have h₂ := hpos _ _ _ ((hk.orthogonal _ _ _).trans hu) hl' ((hw.rotate hk).orthogonal hlw ha.symm)
  have h₃ := (h.minus_jet hk hs hb hp hz hlw hw hu).2
  rw [ht,← mul_add,← mul_assoc,show 4 * (2*a) * a = 8 * a^2 by ring] at h₃
  have hh := lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hsq) (add_pos h₁ h₂)) h₃
  simp only [map_smul,smul_eq_mul] at hh
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hh hl.le) hl.le

end AncientKRF.Soliton
end

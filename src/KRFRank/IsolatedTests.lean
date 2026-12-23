import KRFRank.LinearRemainder
import KRFRank.RemainderSign
import KRFRank.CommonEnds
import KRFRank.ExhaustSum

/-! # The constant and linear tests exclude all isolated saddles -/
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
open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I₄ M
variable {φ : ℝ → ℝ} {S : Finset M} {V : Set M}
variable [CompactSpace M]
variable {x y : M} {r : ℝ}

theorem CriticalData.residue_tests (h : CriticalData g J f S) :
    0 ≤ ∑ x ∈ S, 1 / hessianProduct g x ∧
    ((∑ x ∈ S, 1 / hessianProduct g x) = 0 →
      ∑ x ∈ S, (f x - 2) / hessianProduct g x = 0) := by
  have he : remainder g f S (fun _ => 1) =
      0 - (residueMass * 8) * ∑ x ∈ S, 1 / hessianProduct g x := by
    rw [remainder,deriv_const',deriv_const',integral_zero,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [residue]; ring
  have hh := h.constant_le
  rw [he,sub_nonpos] at hh
  have hm : 0 < residueMass * 8 := mul_pos residueMass_pos (by norm_num)
  refine ⟨nonneg_of_mul_nonneg_right hh hm,?_⟩
  intro hzero
  have h₁ := h.linear_zero (by rw [he,hzero,mul_zero,sub_zero])
  have h₂ : remainder g f S linearTest =
      0 - (residueMass * 8) * ∑ x ∈ S, (f x - 2) / hessianProduct g x := by
    rw [remainder,linearTest_deriv,deriv_const',integral_zero,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [residue,linearTest]; ring
  rw [h₂,zero_sub,neg_eq_zero] at h₁
  exact (mul_eq_zero.mp h₁).resolve_left hm.ne'

variable [ConnectedSpace M]

theorem CriticalData.isolated_levels (h : CriticalData g J f S)
    (hf : ∃ x y, f x ≠ f y) (hr : 0 < r) (hm : CommonSpeed g f r) (hx : x ∈ S) :
    (hessianProduct g x = 8*r^2 ∧ |f x - 2| = 4*r) ∨
    (hessianProduct g x = -(8*r^2) ∧ f x = 2) :=
  (hm.levels hr h.kahler h.soliton h.normalized hf (h.bk x)
    ((h.mem x).mp hx).1).resolve_left fun h' => ((h.mem x).mp hx).2 h'.1

theorem CriticalData.only_positive (h : CriticalData g J f S) (hc : RiemannianMetricComplete g)
    (hf : ∃ x y, f x ≠ f y) (hr : 0 < r) (hm : CommonSpeed g f r)
    (hp : gradFun g f p = 0) (hz : hessianProduct g p = 0)
    (hx : x ∈ S) (hx' : 0 < hessianProduct g x) :
    ∀ y ∈ S, y = x := by
  classical
  have hr' : 0 < 8*r^2 := by positivity
  obtain ⟨hZ,hxv⟩ := (h.isolated_levels hf hr hm hx).resolve_right fun he =>
    hx'.not_ge (he.1.trans_le (neg_nonpos.mpr hr'.le))
  have hxv' : f x - 2 ≠ 0 := abs_pos.mp (by rw [hxv]; positivity)
  have hn : ∀ y ∈ S, y ≠ x → hessianProduct g y = -(8*r^2) ∧ f y = 2 := by
    intro y hy hy'
    exact (h.isolated_levels hf hr hm hy).resolve_left fun he =>
      hy' (h.unique_positive hc hf hr hm hp hz hx hx' hy (hr'.trans_eq he.1.symm))
  obtain ⟨h₁,h₂⟩ := h.residue_tests
  have hlt : 0 < ∑ z ∈ S, 1 / hessianProduct g z := by
    refine lt_of_le_of_ne h₁ ?_
    intro he
    have hl := h₂ he.symm
    have hh : ∑ z ∈ S.erase x, (f z - 2) / hessianProduct g z = 0 := by
      apply Finset.sum_eq_zero
      intro z hz'
      obtain ⟨hne,hm'⟩ := Finset.mem_erase.mp hz'
      rw [(hn z hm' hne).2,sub_self,zero_div]
    rw [← Finset.add_sum_erase S _ hx,hh,add_zero] at hl
    exact div_ne_zero hxv' hx'.ne' hl
  intro y hy
  by_contra hne
  have he : ∑ z ∈ (S.erase x).erase y, 1 / hessianProduct g z ≤ 0 := by
    apply Finset.sum_nonpos
    intro z hz'
    obtain ⟨hzx,hz''⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp hz').2
    rw [(hn z hz'' hzx).1]
    exact div_nonpos_of_nonneg_of_nonpos zero_le_one (neg_nonpos.mpr hr'.le)
  rw [sum_two hx hy (Ne.symm hne),hZ,(hn y hy hne).1,div_neg_eq_neg_div,add_neg_cancel,zero_add] at hlt
  exact hlt.not_ge he

end AncientKRF.Soliton
end

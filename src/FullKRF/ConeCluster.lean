import FullKRF.ConeRates

/-! # Accumulation profiles at diverging scalar curvature -/
noncomputable section
namespace AncientKRF.Paper.Isotropic.Pinching
open Filter Set Topology Matrix
open scoped ComplexConjugate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Profile
variable {K : ℝ → Profile ι → Prop} {s : ℝ}

def Cluster (K : ℝ → Profile ι → Prop) (V : Profile ι) :=
  ∃ (r : ℕ → ℝ) (U : ℕ → Profile ι),
    Tendsto r atTop atTop ∧ (∀ k, K (r k) (U k)) ∧ Conv U V

def Planes (K : ℝ → Profile ι → Prop) (s : ℝ) :=
  ∀ V, Cluster K V → ∀ z w, Ortho z w → 0 ≤ V.plane s z w

def Floors (K : ℝ → Profile ι → Prop) (s : ℝ) :=
  ∀ V, Cluster K V → ∀ i, s ≤ V.l i

structure Criteria (K : ℝ → Profile ι → Prop) : Prop where
  bound : ∃ L, 0 ≤ L ∧ ∀ r V, K r V → V.Bounded L
  plane : ∀ s, 0 < s → ¬ Planes K s → ∀ C : ℝ, ∃ r U, C < r ∧ K r U ∧
    ∃ z w, Ortho z w ∧ U.plane s z w ≤ 0 ∧ U.speed s z w ≤ 0
  eigen : ∀ s, 0 < s → ¬ Floors K s → ∀ C : ℝ, ∃ r U, C < r ∧ K r U ∧
    ∃ i, U.l i ≤ s ∧ U.drift s i ≤ 0

theorem closed_planes (K : ℝ → Profile ι → Prop) : IsClosed {s | Planes K s} := by
  simp only [Planes,Set.ofPred_forall]
  refine isClosed_iInter fun V => isClosed_iInter fun _ => isClosed_iInter fun z =>
    isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_le continuous_const ?_
  unfold plane
  fun_prop

theorem closed_floors (K : ℝ → Profile ι → Prop) : IsClosed {s | Floors K s} := by
  simp only [Floors,Set.ofPred_forall]
  exact isClosed_iInter fun V => isClosed_iInter fun _ =>
    isClosed_iInter fun i => isClosed_le continuous_id continuous_const

theorem Planes.positive (h : Planes K s) {V : Profile ι} (hv : Cluster K V) :
    (deformed V.R V.l s).PositiveCone := by
  apply of_ortho
  intro z w hw
  rw [← V.plane_eq s hw]
  exact h V hv z w hw

theorem initial (h : ∀ r V, K r V → (∀ z w, Ortho z w → 0 ≤ V.plane s z w) ∧
    (∀ i, s ≤ V.l i)) : Planes K s ∧ Floors K s := by
  constructor
  · rintro V ⟨r,U,_,hu,hc⟩ z w hw
    exact ge_of_tendsto (hc.plane tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds)
      (.of_forall fun k => (h _ _ (hu k)).1 z w hw)
  rintro V ⟨r,U,_,hu,hc⟩ i
  exact ge_of_tendsto (hc.eigen i) (.of_forall fun k => (h _ _ (hu k)).2 i)

omit [Fintype ι] [DecidableEq ι] in
theorem large_product {f r : ℕ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a))
    (ha : 0 < a) (hr : Tendsto r atTop atTop) (C : ℝ) : ∃ k, C < f k * r k := by
  obtain ⟨k,hk,hk',hk''⟩ := ((h.eventually (Ioi_mem_nhds (show a/2 < a by linarith))).and
    ((hr.eventually (eventually_gt_atTop (C/(a/2)))).and
      (hr.eventually (eventually_gt_atTop 0)))).exists
  exact ⟨k,((div_lt_iff₀' (by positivity : 0 < a/2)).mp hk').trans
    (mul_lt_mul_of_pos_right hk hk'')⟩

theorem planes_escape (h : ¬ Planes K s) (C : ℝ) :
    ∃ r V, K r V ∧ ∃ z w, Ortho z w ∧ C < -(V.plane s z w) * r := by
  unfold Planes at h
  push Not at h
  obtain ⟨V,⟨r,U,hr,hu,hc⟩,z,w,hw,hh⟩ := h
  obtain ⟨k,hk⟩ := large_product
    (hc.plane tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds).neg
    (neg_pos.mpr hh) hr C
  exact ⟨_,_,hu k,z,w,hw,hk⟩

theorem floors_escape (h : ¬ Floors K s) (C : ℝ) :
    ∃ r V, K r V ∧ ∃ i, C < (s - V.l i) * r := by
  unfold Floors at h
  push Not at h
  obtain ⟨V,⟨r,U,hr,hu,hc⟩,i,hh⟩ := h
  obtain ⟨k,hk⟩ := large_product (tendsto_const_nhds.sub (hc.eigen i))
    (sub_pos.mpr hh) hr C
  exact ⟨_,_,hu k,i,hk⟩

end Profile

end AncientKRF.Paper.Isotropic.Pinching
end

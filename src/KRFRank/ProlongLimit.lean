import KRFRank.ProlongApprox
import Mathlib.Topology.Algebra.Order.Field

/-! # A nonzero cubic prolongation forces a complex rank one endomorphism -/
noncomputable section
open scoped ContDiff Topology
open Set Filter
namespace AncientKRF.Holonomy

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false

local notation "EndV" => V →L[ℝ] V
local notation "df" => fderiv ℝ
variable {L : Submodule ℝ (V →L[ℝ] V)} {d r : ℕ} {P Q : V → V}

local notation "Form" => V →L[ℝ] V →L[ℝ] ℝ
variable {G : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] V} {x u y : V}

theorem end_tendsto {A : ℕ → EndV} {B : EndV}
    (h : ∀ v, Tendsto (fun n => A n v) atTop (𝓝 (B v))) :
    Tendsto A atTop (𝓝 B) := by
  let b := Module.finBasis ℝ V
  let e : (Fin (Module.finrank ℝ V) → V) ≃ₗ[ℝ] (V →L[ℝ] V) :=
    (b.constr ℝ).trans LinearMap.toContinuousLinearMap
  have he : Tendsto (fun n => e.symm (A n)) atTop (𝓝 (e.symm B)) :=
    tendsto_pi_nhds.mpr fun i => h (b i)
  have hc : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  simpa only [Function.comp_def,LinearEquiv.apply_symm_apply] using (hc.tendsto _).comp he

theorem Hermitian.limit_zero (m : Hermitian G J) {w : ℕ → V} {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hb : ∀ n, G (w n) (w n) ≤ c n) :
    Tendsto w atTop (𝓝 0) := by
  obtain ⟨b,hb',hk⟩ := m.lower
  have ht : Tendsto (fun n => Real.sqrt (c n / b)) atTop (𝓝 0) := by
    simpa using (hc.div_const b).sqrt
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => Real.le_sqrt_of_sq_le ?_) ht
  rw [le_div_iff₀ hb',mul_comm]
  exact (hk _).trans (hb n)

theorem Active.rank_one (ha : Active L 2) (m : Hermitian G J) (hj : ComplexLinear L J)
    (hl : CommutatorClosed L) (ht : QuadraticTest L) :
    ∃ x y, G x x = 1 ∧ G y y = 1 ∧ lineMap G J x y ∈ L := by
  choose d hd hh using ha.unbounded hl ht
  choose p hp using fun n => (hh n).approximation m hj
  choose A hA using fun n => (hp n).2
  obtain ⟨q,hq,r,hr,hp'⟩ :=
    (m.compact.prod m.compact).tendsto_subseq (fun n => (hp n).1)
  refine ⟨q.1,q.2,hq.1,hq.2,?_⟩
  have hd' : Tendsto (fun n => (d n : ℝ) + 1) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    exact (show (n:ℝ) ≤ d n by exact_mod_cast (show n ≤ d n by have := hd n; omega)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hi : Tendsto (A ∘ r) atTop (𝓝 (lineMap G J q.1 q.2)) := by
    apply end_tendsto
    intro z
    have hc : Continuous (fun t : V × V => lineMap G J t.1 t.2 z) := by
      simp only [lineMap_apply]
      fun_prop
    have hu := (hc.tendsto q).comp hp'
    have hv := m.limit_zero ((tendsto_const_nhds (x := G z z)).div_atTop (hd'.comp hr.tendsto_atTop)) (w := fun n => A (r n) z - lineMap G J (p (r n)).1 (p (r n)).2 z)
        (fun n => (hA (r n)).2 z)
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using hv.add hu
  exact L.isClosed_of_finiteDimensional.mem_of_tendsto hi
    (Eventually.of_forall fun n => (hA (r n)).1)

end AncientKRF.Holonomy
end

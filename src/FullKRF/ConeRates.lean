import FullKRF.ConeStates

/-! # Continuity of the normalized pinching tests and contact inequalities -/
noncomputable section
namespace AncientKRF.Paper.Isotropic.Pinching
open Filter Set Topology Matrix
open scoped ComplexConjugate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Profile
variable {U : ℕ → Profile ι} {V : Profile ι}
    {z w : ℕ → Vec ι} {a b : Vec ι} {s : ℕ → ℝ} {r : ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem real_limit {u : ℕ → ℂ} {a : ℂ} (h : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun i => (u i).re) atTop (𝓝 a.re) :=
  (Complex.continuous_re.tendsto _).comp h

theorem Conv.eval (h : Conv U V) {c d : ℕ → Vec ι} {x y : Vec ι}
    (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b))
    (hc : Tendsto c atTop (𝓝 x)) (hd : Tendsto d atTop (𝓝 y)) :
    Tendsto (fun k => (U k).R.eval (z k) (w k) (c k) (d k)) atTop (𝓝 (V.R.eval a b x y)) :=
  h.1 hz hw hc hd

theorem Conv.sec (h : Conv U V) (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b)) :
    Tendsto (fun k => (U k).R.sec (z k) (w k)) atTop (𝓝 (V.R.sec a b)) :=
  real_limit (h.eval hz.star hw.star hz hw)

theorem Conv.eigen (h : Conv U V) (i : ι) :
    Tendsto (fun k => (U k).l i) atTop (𝓝 (V.l i)) :=
  tendsto_pi_nhds.mp h.2 i

theorem Conv.norm (h : Conv U V) :
    Tendsto (fun k => tr ((U k).l^2)) atTop (𝓝 (tr (V.l^2))) := by
  simp only [tr,Pi.pow_apply]
  exact tendsto_finsetSum _ fun i _ => (h.eigen i).pow 2

theorem Conv.drift (h : Conv U V) (hs : Tendsto s atTop (𝓝 r)) (i : ι) :
    Tendsto (fun k => (U k).drift (s k) i) atTop (𝓝 (V.drift r i)) := by
  unfold Profile.drift
  exact (tendsto_finsetSum _ fun j _ => (h.eigen j).mul
    (h.sec (tendsto_const_nhds (x := unit i)) (tendsto_const_nhds (x := unit j)))).sub
    (hs.mul h.norm)

theorem Conv.plane (h : Conv U V) (hs : Tendsto s atTop (𝓝 r))
    (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b)) :
    Tendsto (fun k => (U k).plane (s k) (z k) (w k)) atTop (𝓝 (V.plane r a b)) :=
  ((h.sec hz hw).sub (hs.mul
    ((real_limit (limit_diag h.2 hz.star hz)).add (real_limit (limit_diag h.2 hw.star hw))))).add (hs.pow 2)

theorem Conv.weighted (h : Conv U V) (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun k => (Pinching.weighted (U k).R (U k).l (star (z k)) (z k)).re) atTop
      (𝓝 (Pinching.weighted V.R V.l (star a) a).re) := by
  apply real_limit
  exact tendsto_finsetSum _ fun i _ => (h.eigen i).ofReal.mul
    (h.eval hz.star (tendsto_const_nhds (x := unit i)) hz (tendsto_const_nhds (x := unit i)))

theorem Conv.reaction (h : Conv U V) (hz : Tendsto z atTop (𝓝 a))
    (hw : Tendsto w atTop (𝓝 b)) :
    Tendsto (fun k => (U k).R.reaction (z k) (w k)) atTop (𝓝 (V.R.reaction a b)) := by
  simp_rw [← q_sec]
  apply real_limit
  unfold q sq mix
  refine Tendsto.add ?_ (tendsto_const_nhds.mul (Tendsto.sub ?_ ?_))
  · refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (h.eval hz.star hw.star tendsto_const_nhds tendsto_const_nhds).mul
      (h.eval hz hw tendsto_const_nhds tendsto_const_nhds)
  · refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (h.eval hz.star tendsto_const_nhds hz tendsto_const_nhds).mul
      (h.eval hw.star tendsto_const_nhds hw tendsto_const_nhds)
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact (h.eval hz.star tendsto_const_nhds hw tendsto_const_nhds).mul
    (h.eval hw.star tendsto_const_nhds hz tendsto_const_nhds)

theorem Conv.speed (h : Conv U V) (hs : Tendsto s atTop (𝓝 r))
    (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b)) :
    Tendsto (fun k => (U k).speed (s k) (z k) (w k)) atTop (𝓝 (V.speed r a b)) :=
  ((h.reaction hz hw).sub ((tendsto_const_nhds.mul hs).mul
    ((h.weighted hz).add (h.weighted hw)))).add ((tendsto_const_nhds.mul (hs.pow 2)).mul h.norm)

end Profile

end AncientKRF.Paper.Isotropic.Pinching
end

import FullKRF.ConeLimits

/-! # Unit scalar curvature profiles and limits in a Ricci eigenframe -/
noncomputable section
namespace AncientKRF.Paper.Isotropic.Pinching
open Filter Set Topology Matrix
open scoped ComplexConjugate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Profile (ι : Type*) [Fintype ι] [DecidableEq ι] where
  R : Form ι
  l : ι → ℝ
  bianchi : Bianchi R
  eins : ric R = diag l
  trace : tr l = 1

namespace Profile

def Conv (U : ℕ → Profile ι) (V : Profile ι) := FormLimit (fun k => (U k).R) V.R ∧
  Tendsto (fun k => (U k).l) atTop (𝓝 V.l)

def Bounded (V : Profile ι) (L : ℝ) :=
  (∀ i j p q, ‖entries V.R i j p q‖ ≤ L) ∧ (∀ i, V.l i ∈ Icc 0 1)

def plane (V : Profile ι) (s : ℝ) (z w : Vec ι) :=
  V.R.sec z w - s * ((diag V.l (star z) z).re + (diag V.l (star w) w).re) + s^2

def speed (V : Profile ι) (s : ℝ) (z w : Vec ι) :=
  V.R.reaction z w - 2 * s * ((weighted V.R V.l (star z) z).re +
    (weighted V.R V.l (star w) w).re) + 2 * s^2 * tr (V.l^2)

def drift (V : Profile ι) (s : ℝ) (i : ι) :=
  (∑ j, V.l j * V.R.sec (unit i) (unit j)) - s * tr (V.l^2)

theorem plane_eq (V : Profile ι) (s : ℝ) {z w : Vec ι} (h : Ortho z w) :
    V.plane s z w = (deformed V.R V.l s).sec z w := by
  rw [h.test,V.trace,mul_one,plane]

omit [DecidableEq ι] in
theorem limit_diag {l : ℕ → ι → ℝ} {v : ι → ℝ} {z w : ℕ → Vec ι} {a b : Vec ι}
    (hl : Tendsto l atTop (𝓝 v)) (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b)) :
    Tendsto (fun k => diag (l k) (z k) (w k)) atTop (𝓝 (diag v a b)) := by
  unfold diag act dotProduct
  exact tendsto_finsetSum _ fun i _ =>
    (((tendsto_pi_nhds.mp hl i).ofReal.mul (tendsto_pi_nhds.mp hz i)).mul
      (tendsto_pi_nhds.mp hw i))

theorem compact {U : ℕ → Profile ι} {L : ℝ} (hL : 0 ≤ L) (hu : ∀ k, (U k).Bounded L) :
    ∃ (V : Profile ι) (φ : ℕ → ℕ), StrictMono φ ∧ Conv (U ∘ φ) V := by
  have ht (k : ℕ) : (U k).l ∈ Icc (0 : ι → ℝ) 1 :=
    ⟨fun i => ((hu k).2 i).1,fun i => ((hu k).2 i).2⟩
  obtain ⟨v,_,φ,hφ,hv⟩ := isCompact_Icc.tendsto_subseq ht
  obtain ⟨R,ψ,hψ,hr⟩ := compact_entries (S := fun k => (U (φ k)).R) hL fun k => (hu _).1
  let S := U ∘ (φ ∘ ψ)
  have hl : Tendsto (fun k => (S k).l) atTop (𝓝 v) := hv.comp hψ.tendsto_atTop
  have he (a b c d : Vec ι) :
      Tendsto (fun k => (S k).R.eval a b c d) atTop (𝓝 (R.eval a b c d)) :=
    hr tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
  refine ⟨⟨R,v,?_,?_,?_⟩,φ ∘ ψ,hφ.comp hψ,hr,hl⟩
  · intro a b c d
    exact tendsto_nhds_unique_of_eventuallyEq
      (((he a b c d).sub (he a d c b)).add (he a c d b)) tendsto_const_nhds
      (.of_forall fun k => (S k).bianchi a b c d)
  · funext a b
    have hh : Tendsto (fun k => ric (S k).R a b) atTop (𝓝 (ric R a b)) :=
      tendsto_finsetSum _ fun i _ => he a (unit i) b (unit i)
    exact tendsto_nhds_unique_of_eventuallyEq hh
      (limit_diag hl tendsto_const_nhds tendsto_const_nhds)
      (.of_forall fun k => congrFun (congrFun (S k).eins a) b)
  have hh : Tendsto (fun k => tr (S k).l) atTop (𝓝 (tr v)) :=
    tendsto_finsetSum _ fun i _ => tendsto_pi_nhds.mp hl i
  exact tendsto_nhds_unique_of_eventuallyEq hh tendsto_const_nhds
    (.of_forall fun k => (S k).trace)

end Profile

end AncientKRF.Paper.Isotropic.Pinching
end

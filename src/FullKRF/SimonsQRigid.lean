import FullKRF.SimonsQFlat
import FullKRF.SimonsQField

/-! # Rigidity for a compact family with no vanishing dual support -/
noncomputable section
namespace AncientKRF.Paper.Simons
open Rigidity CurvatureTrace
open scoped RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "EndV" => Module.End ℝ V
local notation "𝓡" => Rigidity.Operator V
variable {H : Submodule ℝ (Module.End ℝ V)}
    {R T : Rigidity.Operator V} {A B : Module.End ℝ V} {x y z w : V}
    {U : Submodule ℝ (Rigidity.Operator V)} {E : Submodule ℝ V}

namespace Reaction
variable {ι : Type*} [Fintype ι] {e : OrthonormalBasis ι ℝ V}
    {S : Rigidity.Operator V} {c : ℝ}
open DifferentialGeometry.Geometry.Curvature Isotropic Isotropic.Pinching
local notation "Pairs" => Vec ι × Vec ι

open Matrix Set Filter Topology TensorNorm
variable [FiniteDimensional ℝ V]

open DualSlice

theorem compare (hs : System H) (hr : Curvature H R) (hS : Curvature H S)
    (he : ric e R = ric e S) (hu : UnitPoint (tests H e) S)
    (hl : ∀ p ∈ base (tests H e) S, 1 ≤ p R) : R = S := by
  have ht : Curvature H (R-S) := (tensors H).sub_mem hr hS
  have hw : weak e (R-S) := by
    apply (tests_curv ht).mp
    apply hu.test.mpr
    intro p hp
    rw [map_sub,hp.1,sub_nonneg]
    exact hl p hp
  have hz : ric e (R-S) = 0 := by
    apply LinearMap.ext
    intro v
    rw [ric_apply]
    simp only [LinearMap.sub_apply,Finset.sum_sub_distrib,
      ← ric_apply,he,sub_self,LinearMap.zero_apply]
  exact sub_eq_zero.mp (flat hs ht hw hz)

theorem rigid [DecidableEq ι] {K : Set (Rigidity.Operator V)} (hK : IsCompact K)
    (hs : System H) (hS : Curvature H S) (hu : UnitPoint (tests H e) S)
    (hi : Invariant S) (hd : ric e S = c • (1 : EndV)) (hc : 0 < c)
    (ht : ∀ T ∈ K, Curvature H T) (he : ∀ T ∈ K, ric e T = c • (1 : EndV))
    (hf : ∀ T ∈ K, ∀ x y, Fixes S (T x y))
    (hp : ∀ T ∈ K, ∀ p ∈ base (tests H e) S, 0 < p T)
    (hm : ∀ T ∈ K, ∀ p ∈ base (tests H e) S, (∀ Y ∈ K, p T ≤ p Y) →
      0 ≤ -p (field e H c T)) : ∀ T ∈ K, T = S := by
  intro T hT
  apply compare hs (ht _ hT) hS ((he _ hT).trans hd.symm) hu
  intro p hP
  have hcont : Continuous (fun y : 𝓡 × (𝓡 →L[ℝ] ℝ) => y.2 y.1) :=
    continuous_snd.clm_apply continuous_fst
  obtain ⟨⟨Y,q⟩,hy,hl⟩ := (hK.prod hu.compact).exists_isMinOn ⟨(T,p),hT,hP⟩ hcont.continuousOn
  have hY : Y ∈ K := hy.1
  have hq : q ∈ base (tests H e) S := hy.2
  have hh (Z) (hZ : Z ∈ K) (l) (hL : l ∈ base (tests H e) S) : q Y ≤ l Z :=
    hl (show (Z,l) ∈ K ×ˢ base (tests H e) S from ⟨hZ,hL⟩)
  have h₁ := hm Y hY q hq (fun Z hZ => hh Z hZ q hq)
  rw [field_eq (ht _ hY),map_sub,map_smul,smul_eq_mul,neg_nonneg,sub_nonpos] at h₁
  have h₂ : Curvature H (Y - q Y • S) :=
    (tensors H).sub_mem (ht _ hY) ((tensors H).smul_mem _ hS)
  obtain ⟨hy',h₀⟩ := hu.support hq (fun l hL => hh Y hY l hL)
  have h₃ := field_inward hs e S c _ hy' q hq h₀
  rw [field_eq h₂,map_sub,map_smul,smul_eq_mul,h₀,mul_zero,sub_zero] at h₃
  exact le_trans (contact hs (ht _ hY) hS (hf _ hY) hi (he _ hY) hd hc
    q.toLinearMap hq.1 (hp _ hY _ hq) h₃ h₁) (hh T hT p hP)

end Reaction

end AncientKRF.Paper.Simons
end

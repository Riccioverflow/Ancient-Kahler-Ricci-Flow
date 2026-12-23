import KRFSphere.TestGerm
import KRFSphere.Perturb

/-! # Strong maximum principle for continuous functions on complex disks -/
noncomputable section
open Bundle Manifold Set Function Filter FiberBundle
open scoped Topology Manifold ContDiff Bundle
open DifferentialGeometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative exteriorDerivative_apply
  exteriorDerivative_localRepresentation localRep_contDiffOn)
namespace AncientKRF.Sphere.Calculus
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₁" => 𝓘(ℝ,E)
local notation "I₀" => 𝓘(ℝ,ℂ)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

variable {u : ℂ → M} {p : ℂ} {r : M → ℝ}

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open Parallel Dolbeault
variable [FiniteDimensional ℝ E] [T2Space M]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M}

open DifferentialGeometry.Geometry.Operator

variable {b : M → ℝ}



theorem const_near_max (hk : IsKahler g J)
    (hu : ∀ z, ComplexAt (D := ℂ) J u z) (hb : Continuous b)
    (h : SubharmonicAlong g J b u) (hp : ∀ z, b (u z) ≤ b (u p)) :
    ∀ᶠ z in 𝓝 p, b (u z) = b (u p) := by
  by_contra hn
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun z => (hu z).regular.continuousAt
  obtain ⟨F,S,T,ho,ht,hp',hm,hF,hi,hs⟩ := projection hu p
  have hW : ContinuousOn (F ∘ u) T := hF.continuousOn.comp hc.continuousOn hm
  obtain ⟨q,z,hz,hne,hb',hmin⟩ :=
    nearest_max (b := b ∘ u) (p := p) (hb.comp hc) hn ht hp' hW hi
  obtain ⟨r,hr,hd,hg⟩ := test_germ hu ho (hm hz) hF (hs z hz) hne
  obtain ⟨f,hf,hmono,hpos⟩ := increasing_test g J hr (derivative_plane hk (hu z) hr hd)
  have hr' : ContMDiff I₁ Iᵣ ∞ (f ∘ r) := hf.contMDiff.comp hr
  have hloc : ∀ᶠ y in 𝓝 z, y ≠ z → (b ∘ u) y = (b ∘ u) z →
      ((f ∘ r) ∘ u) y < ((f ∘ r) ∘ u) z := by
    filter_upwards [ht.eventually_mem hz,hmin,hg] with y hy h' h'' hne' heq
    apply hmono
    change r (u y) < r (u z)
    rw [h'',hg.self_of_nhds,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    have hne'' : (F ∘ u) y - (F ∘ u) z ≠ 0 :=
      sub_ne_zero.mpr (fun h => hne' (hi hy hz h))
    linarith only [h' heq,pow_pos (norm_pos_iff.mpr hne'') 2]
  have hn' : ∀ᶠ y in 𝓝 z, y ∈ T ∧
      0 < levi g J (f ∘ r) (u y) (vel u y 1) (vel u y 1) :=
    (ht.eventually_mem hz).and ((continuous_test hk hr' hu).continuousAt.eventually
      (Ioi_mem_nhds hpos))
  obtain ⟨ε,hε,w,⟨hw,hv⟩,hmax⟩ :=
    local_perturb (hb.comp hc) (hr'.continuous.comp hc)
      (fun a => (hp a).trans_eq hb'.symm) hloc hn'
  have hin : ∀ᶠ y in 𝓝 w, y ≠ w → u y ≠ u w := by
    filter_upwards [ht.eventually_mem hw] with y hy hn he
    exact hn (hi hy hw (congrArg F he))
  have htest := h w hin (fun y => ε * (f ∘ r) y) (contMDiff_const.mul hr') hmax
  have e (v : TangentSpace I₁ (u w)) := hessFun_mul_add_const g hr' ε 0 (u w) v v
  simp only [add_zero] at e
  rw [levi_apply,e,e,← mul_add] at htest
  exact (mul_pos hε hv).not_ge htest

end AncientKRF.Sphere.Calculus
end

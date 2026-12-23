import KRFRank.ReflectionFamily
import DifferentialGeometry.Geometry.Comparison.Variation.Curve.PrescribedTangentInOpenSet

/-! # The center derivative of a symmetry at its center is twice the identity -/
noncomputable section
open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Connection

namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
local notation "I₀" => ModelWithCorners.prod I₁ I₁
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

variable {S : M → M → M}

omit [T2Space M] [SigmaCompactSpace M] [IsManifold (𝓡 n) ∞ M] in
theorem reflection_center (hs : ContMDiff I₀ I₁ ∞ (uncurry S)) (hf : ∀ x, S x x = x)
    (hn : ∀ x (v : TangentSpace I₁ x), mfderiv I₁ I₁ (S x) x v = -v)
    (x : M) (v : TangentSpace I₁ x) :
    (mfderiv I₁ I₁ (fun y => S y x) x v : En) = v + v := by
  let D : En × En →L[ℝ] En := mfderiv I₀ I₁ (uncurry S) (x,x)
  have hd := hs.mdifferentiable (by decide)
  have hl : (mfderiv I₁ I₁ (fun y => S y x) x v : En) = D (v,0) := by
    have hu : MDifferentiable I₁ I₀ (fun y : M => (id y,x)) :=
      mdifferentiable_id.prodMk mdifferentiable_const
    have he := mfderiv_comp_apply x (hd _) (hu x) v
    rw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const,mfderiv_id,mfderiv_const] at he
    exact he
  have hr : D (0,v) = (-v : En) := by
    have hu : MDifferentiable I₁ I₀ (fun y : M => (x,id y)) :=
      mdifferentiable_const.prodMk mdifferentiable_id
    have he := mfderiv_comp_apply x (hd _) (hu x) v
    rw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id,mfderiv_const,mfderiv_id] at he
    exact he.symm.trans (hn x v)
  have hb : D (v,v) = v := by
    have he : uncurry S ∘ (fun y : M => (id y,id y)) = id := funext hf
    have hq := congrArg (fun a : M → M => mfderiv I₁ I₁ a x v) he
    rw [mfderiv_comp_apply x (hd _) ((mdifferentiable_id.prodMk mdifferentiable_id) x),
      mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_id,mfderiv_id] at hq
    exact hq
  rw [hl,show ((v,0) : En × En) = (v,v) - (0,v) by simp,map_sub,hb,hr,sub_neg_eq_add]

omit [T2Space M] [SigmaCompactSpace M] in
theorem reflection_path (hs : ContMDiff I₀ I₁ ∞ (uncurry S)) (hf : ∀ x, S x x = x)
    (hn : ∀ x (v : TangentSpace I₁ x), mfderiv I₁ I₁ (S x) x v = -v)
    (x : M) (v : TangentSpace I₁ x) :
    ∃ c : ℝ → M, ContMDiff Iᵣ I₁ ∞ c ∧ c 0 = x ∧
      (mfderiv Iᵣ I₁ (fun t => S (c t) (S x x)) 0 (1 : ℝ) : En) = v := by
  obtain ⟨c,hc,_,hx,hv⟩ := Comparison.Variation.Curve.exists_smooth_curve
    (I := I₁) x ((1/2 : ℝ) • v) univ isOpen_univ (mem_univ x)
  refine ⟨c,hc,hx,?_⟩
  rw [hf x]
  have hh : ContMDiff I₁ I₁ ∞ (fun y => S y x) := hs.comp (contMDiff_id.prodMk contMDiff_const)
  have he := mfderiv_comp_apply 0 (hh.mdifferentiable (by decide) (c 0))
    (hc.mdifferentiable (by decide) 0) (1 : ℝ)
  rw [hv,hx] at he
  exact he.trans ((reflection_center hs hf hn x ((1/2 : ℝ) • v)).trans (by
    rw [← add_smul,show (1/2 : ℝ) + 1/2 = 1 by norm_num,one_smul]))


end AncientKRF.Sphere.Dolbeault
end

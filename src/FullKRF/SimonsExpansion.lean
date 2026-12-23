import FullKRF.SimonsRicci

/-! # Decomposition of curvature into pairs of infinitesimal rotations in its image algebra -/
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

variable {ι : Type*} [Fintype ι]

def elementary (x y : V) : EndV where
  toFun z := ⟪x,z⟫ • y
  map_add' u v := by rw [inner_add_right,add_smul]
  map_smul' r u := by rw [real_inner_smul_right,mul_smul,RingHom.id_apply]

theorem elementary_sum (e : OrthonormalBasis ι ℝ V) (A : EndV) :
    ∑ p : ι × ι, ⟪A (e p.1),e p.2⟫ • elementary (e p.1) (e p.2) = A := by
  ext z
  rw [Fintype.sum_prod_type]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,elementary,LinearMap.coe_mk,
    AddHom.coe_mk,real_inner_comm _ (A _)]
  have hm (i : ι) : ∑ j, ⟪e j,A (e i)⟫ • ⟪e i,z⟫ • e j = ⟪e i,z⟫ • A (e i) := by
    simp_rw [smul_comm _ ⟪e i,z⟫,← Finset.smul_sum,e.sum_repr']
  simp only [hm,← map_smul,← map_sum,e.sum_repr']

structure Expansion (H : Submodule ℝ EndV) (R : 𝓡) (P Q : ι → EndV) : Prop where
  left : ∀ i, P i ∈ H
  right : ∀ i, Q i ∈ H
  eq : ∀ x y, R x y = ∑ i, ⟪P i x,y⟫ • Q i

theorem Curvature.expand (h : Curvature H R) (e : OrthonormalBasis ι ℝ V) :
    ∃ P Q : ι × ι → EndV, Expansion H R P Q := by
  obtain ⟨L,hL⟩ := (LinearMap.id : H →ₗ[ℝ] H).exists_extend
  let π := H.subtype.comp L
  have hi (A : EndV) (ha : A ∈ H) : π A = A :=
    congrArg Subtype.val (LinearMap.congr_fun hL (⟨A,ha⟩ : H))
  refine ⟨fun p => R (e p.1) (e p.2),fun p => π (elementary (e p.1) (e p.2)),
    fun _ => h.mem _ _,fun _ => (L _).property,fun x y => ?_⟩
  have hh := congrArg π (elementary_sum e (R x y))
  rw [map_sum,hi _ (h.mem x y)] at hh
  simp only [h.swap x y,map_smul] at hh
  exact hh.symm

variable {P Q : ι → Module.End ℝ V}

theorem Expansion.flip (he : Expansion H R P Q) (h : Curvature H R) : Expansion H R Q P := by
  refine ⟨he.right,he.left,?_⟩
  intro x y
  apply LinearMap.ext
  intro z
  apply ext_inner_right ℝ
  intro w
  rw [h.swap,he.eq z w]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,sum_inner,real_inner_smul_left]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end AncientKRF.Paper.Simons
end

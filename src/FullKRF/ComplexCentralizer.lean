import FullKRF.FullStabilizer

/-! # Parallel compatible complex structures on a nonzero Einstein symmetric factor commute -/
noncomputable section
namespace AncientKRF
namespace Paper
open LinearMap CurvatureTrace
namespace Rigidity

set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    {B : LinearMap.BilinForm ℝ V} {A D : Module.End ℝ V}
    {R T : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V}


structure ParallelJ (B : LinearMap.BilinForm ℝ V) (R : Operator V) (J : Module.End ℝ V) : Prop where
  skew : Skew B J
  square : J * J = -1
  parallel : ∀ x y, J * R x y = R x y * J
  kahler : ∀ x y, R (J x) y + R x (J y) = 0

theorem ParallelJ.fixes (h : ParallelJ B R A) : Fixes R A := by
  intro x y
  rw [h.parallel,sub_self,h.kahler]

theorem ParallelJ.commutes (h : ParallelJ B R A) (hd : D ∈ CurvatureTrace.span R) :
    A * D = D * A := by
  refine Submodule.span_induction (p := fun C _ => A * C = C * A) ?_ ?_ ?_ ?_ hd
  · rintro _ ⟨x,y,rfl⟩
    exact h.parallel _ _
  · rw [mul_zero,zero_mul]
  · intro X Y _ _ hx hy
    rw [mul_add,add_mul,hx,hy]
  · intro c X _ hx
    rw [mul_smul_comm,smul_mul_assoc,hx]

theorem SymmetricData.parallelJ_eq [FiniteDimensional ℝ V] [DecidableEq ι]
    {c : ℝ} (h : SymmetricData B R c) (hc : c ≠ 0)
    (e : Module.Basis ι ℝ V) (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hp : ∀ v, v ≠ 0 → 0 < B v v)
    (ha : ParallelJ B R A) (hd : ParallelJ B R D) (hi : Function.Injective (A+D)) :
    A = D := by
  have hm := ha.commutes (h.stabilizer hc e he hp hd.skew hd.fixes)
  have hz : (A + D) * (A - D) = 0 := by
    rw [add_mul,mul_sub,mul_sub,ha.square,hd.square,hm]
    abel
  apply LinearMap.ext
  intro x
  rw [← sub_eq_zero,← LinearMap.sub_apply]
  apply hi
  rw [map_zero]
  exact DFunLike.congr_fun hz x

end Rigidity

end Paper
end AncientKRF
end

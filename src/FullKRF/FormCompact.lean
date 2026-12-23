import FullKRF.TensorTopology
import FullKRF.HomForm

/-! # Extraction of a common limit for maps bounded in a fixed positive form -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
open LinearMap CurvatureTrace
namespace Rigidity

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : Type*} [Fintype ι]
    {B : LinearMap.BilinForm ℝ V} {A D : Module.End ℝ V}
    {R T : Operator V} {e : Module.Basis ι ℝ V} {c : ℝ}

open TensorNorm

theorem form_limit {α : Type*} {l : Filter α} {x y : α → V} {u v : V}
    (B : LinearMap.BilinForm ℝ V) (hx : Tendsto x l (𝓝 u)) (hy : Tendsto y l (𝓝 v)) :
    Tendsto (fun i => B (x i) (y i)) l (𝓝 (B u v)) :=
  apply_tendsto (apply_tendsto (tendsto_const_nhds (x := B)) hx) hy

theorem form_coercive (hp : ∀ v, v ≠ 0 → 0 < B v v) :
    ∃ r : ℝ, 0 < r ∧ ∀ v, r * ‖v‖^2 ≤ B v v := by
  let : ProperSpace V := FiniteDimensional.proper ℝ _
  have hc : Continuous (fun x => B x x) :=
    continuous_iff_continuousAt.mpr fun _ => form_limit B tendsto_id tendsto_id
  have ht (x : V) (hx : x ∈ Metric.sphere (0:V) 1) : 0 < B x x := by
    apply hp
    rintro rfl
    simp at hx
  obtain ⟨r,hr,he⟩ := (isCompact_sphere (0:V) 1).exists_forall_le' hc.continuousOn ht
  refine ⟨r,hr,fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hn := norm_ne_zero_iff.mpr hx
  have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0:V) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,
      inv_mul_cancel₀ hn]
  have h := he _ hu
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at h
  field_simp at h
  linarith only [h]

theorem form_ultra {l : Ultrafilter ℕ} {f : ℕ → V}
    (hp : ∀ v, v ≠ 0 → 0 < B v v) (hb : ∃ C : ℝ, ∀ᶠ i in l, B (f i) (f i) ≤ C) :
    ∃ v, Tendsto f l (𝓝 v) := by
  let : ProperSpace V := FiniteDimensional.proper ℝ _
  obtain ⟨r,hr,h⟩ := form_coercive hp
  obtain ⟨C,hC⟩ := hb
  have he : ∀ᶠ i in l, f i ∈ Metric.closedBall (0:V) (Real.sqrt (C/r)) := by
    filter_upwards [hC] with i hi
    rw [Metric.mem_closedBall,dist_zero_right]
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀' hr).mpr ((h _).trans hi))
  obtain ⟨v,_,hv⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' (l.map f) he
  exact ⟨v,hv⟩

theorem linear_ultra [FiniteDimensional ℝ W] {l : Ultrafilter ℕ} {f : ℕ → V →ₗ[ℝ] W}
    {C : LinearMap.BilinForm ℝ W} (hp : ∀ v, v ≠ 0 → 0 < C v v)
    (hb : ∀ x, ∃ r : ℝ, ∀ᶠ i in l, C (f i x) (f i x) ≤ r) :
    ∃ L, Tendsto f l (𝓝 L) := by
  let e := Module.finBasis ℝ V
  choose r hr using fun i => hb (e i)
  refine form_ultra (homForm_pos e C hp) ⟨∑ i, r i,?_⟩
  filter_upwards [eventually_all.mpr hr] with i hi
  rw [homForm_apply]
  exact Finset.sum_le_sum fun j _ => hi j


end Rigidity

end Paper
end AncientKRF
end

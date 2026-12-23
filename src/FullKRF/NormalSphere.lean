import FullKRF.OrbitLimit
import FullKRF.NormalDirections

/-! # Uniform exclusion of normalized nonzero variations by compactness -/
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

theorem SymmetricData.exclude_sphere [DecidableEq ι] (h : SymmetricData B R c)
    (hc : c ≠ 0) (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hb : LinearMap.IsSymm B) (hp : ∀ v, v ≠ 0 → 0 < B v v) :
    ∀ᶠ u : ℝ in 𝓝 0, ∀ T ∈ Metric.sphere (0 : Operator V) 1 ∩
      (directions e B R : Set (Operator V)), ¬ ∀ x y, remainderAt R T u x y = 0 := by
  let : ProperSpace (Operator V) := FiniteDimensional.proper ℝ _
  have hk := (isCompact_sphere (0 : Operator V) 1).inter_right
    (directions e B R).isClosed_of_finiteDimensional
  apply hk.eventually_forall_of_forall_eventually
  rintro T ⟨hT,ht,hr,ho⟩
  have hn : T ≠ 0 := by
    intro hz
    simp [hz] at hT
  have hn' : ∃ x y, deriv (R x y) T + deriv (T x y) R ≠ 0 := by
    by_contra! hl
    exact hn (h.normal_zero hc e he hb hp ht hr hl ho)
  obtain ⟨x,y,hxy⟩ := hn'
  have ht₀ := remainder_tendsto
    (continuous_fst.tendsto ((0 : ℝ), T)) (continuous_snd.tendsto ((0 : ℝ), T)) R x y
  exact (ht₀.eventually (isOpen_ne.mem_nhds hxy)).mono fun z hz hw => hz (hw x y)

end Rigidity

end Paper
end AncientKRF
end

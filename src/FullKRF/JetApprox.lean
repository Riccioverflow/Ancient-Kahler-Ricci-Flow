import FullKRF.JetEstimate
import FullKRF.JetComposition

/-! # Vanishing distortion of tangent structures, including a pure change of scale -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
open LinearMap CurvatureTrace
namespace Rigidity

set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {l : Filter ℕ}

namespace Jet

structure Approx (g h : Jet V) (e c : ℝ) : Prop where
  metric : ∀ v, |h.Q v - g.Q v| ≤ e * g.Q v
  hol : ∀ v, g.Q (h.J v - g.J v) ≤ e^2 * g.Q v
  curv : ∀ u v w, g.Q (h.R u v w - g.R u v w) ≤ c^2 * g.Q u * g.Q v * g.Q w

theorem related {g h : ℕ → Jet V} {e c : ℕ → ℝ}
    (he : Tendsto e l (𝓝 0)) (hc : Tendsto c l (𝓝 0))
    (H : ∀ i, Approx (g i) (h i) (e i) (c i)) : Related g h l := by
  refine ⟨metric_bound he (fun i => (H i).metric),?_,?_,?_⟩
  · intro v hv
    exact small_error he hv (fun i => (H i).metric _)
  · intro v hv
    have h := he.pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at h
    unfold Null
    apply small_error h hv
    intro i
    rw [abs_of_nonneg (show 0 ≤ (g i).Q _ from (g i).nn _)]
    exact (H i).hol _
  · intro u v w hu hv hw
    exact small_three hc hu hv hw (fun i => (H i).curv _ _ _)

theorem Approx.rescale {g h : Jet V} {e : ℝ} (hm : ∀ v, |h.Q v - g.Q v| ≤ e * g.Q v)
    (hj : h.J = g.J) (hr : h.R = g.R) : Approx g h e 0 := by
  refine ⟨hm,?_,?_⟩
  · intro v
    rw [hj,sub_self,show g.Q 0 = 0 by simp [Q]]
    exact mul_nonneg (sq_nonneg e) (g.nn v)
  · intro u v w
    rw [hr,sub_self,show g.Q 0 = 0 by simp [Q]]
    simp


end Jet
end Rigidity

end Paper
end AncientKRF
end

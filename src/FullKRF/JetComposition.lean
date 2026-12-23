import FullKRF.TangentJet

/-! # Comparison of two moving tangent structures through a shared reference -/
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
variable {g h k : ℕ → Jet V} {v w : ℕ → V}

namespace Related
theorem null (H : Related g h l) : Null g l v ↔ Null h l v := by
  constructor
  · intro hv
    have ht := (H.metric v hv.bounded).add hv
    simpa only [Null,sub_add_cancel,add_zero] using ht
  · intro hv
    have ht := Tendsto.sub hv (H.metric v ((H.bounded v).mpr hv.bounded))
    simpa only [Null,sub_sub_cancel,sub_zero] using ht

theorem symm (H : Related g h l) : Related h g l := by
  refine ⟨fun v => (H.bounded v).symm,?_,?_,?_⟩
  · intro v hv
    simpa only [neg_sub,neg_zero] using (H.metric v ((H.bounded v).mpr hv)).neg
  · intro v hv
    apply H.null.mp
    simpa only [neg_sub] using (H.hol v ((H.bounded v).mpr hv)).neg
  · intro u v w hu hv hw
    apply H.null.mp
    simpa only [neg_sub] using (H.curv u v w ((H.bounded u).mpr hu)
      ((H.bounded v).mpr hv) ((H.bounded w).mpr hw)).neg

theorem trans (H : Related g h l) (K : Related h k l) : Related g k l := by
  refine ⟨fun v => (H.bounded v).trans (K.bounded v),?_,?_,?_⟩
  · intro v hv
    simpa only [sub_add_sub_cancel,add_zero] using
      (K.metric v ((H.bounded v).mp hv)).add (H.metric v hv)
  · intro v hv
    simpa only [sub_add_sub_cancel] using
      (H.null.mpr (K.hol v ((H.bounded v).mp hv))).add (H.hol v hv)
  · intro u v w hu hv hw
    simpa only [sub_add_sub_cancel] using
      (H.null.mpr (K.curv u v w ((H.bounded u).mp hu) ((H.bounded v).mp hv)
        ((H.bounded w).mp hw))).add (H.curv u v w hu hv hw)

theorem pair (H : Related g h l) (hv : Bounded g l v) (hw : Bounded g l w) :
    Tendsto (fun i => (h i).B (v i) (w i) - (g i).B (v i) (w i)) l (𝓝 0) := by
  have ht := (((H.metric _ (hv.add hw)).sub (H.metric v hv)).sub (H.metric w hw)).div_const 2
  norm_num at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  linarith only [(h i).polar (v i) (w i),(g i).polar (v i) (w i)]

end Related

end Jet
end Rigidity

end Paper
end AncientKRF
end

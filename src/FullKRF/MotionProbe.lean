import FullKRF.MotionFamily

/-! # Embedding the isometry group by a continuous invariant function on pairs -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Conjugacy
set_option maxHeartbeats 850000

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Motion
open Metric
variable {X : Type*} [MetricSpace X] [CompactSpace X]
local notation "Iso" => X ≃ᵢ X
local notation "Probe" => C(X × X, ℝ)


structure Kernel (X : Type*) [MetricSpace X] where
  K : X → X → ℝ
  cont : Continuous (fun p : X × X => K p.1 p.2)
  invariant : ∀ (f : X ≃ᵢ X) x y, K (f x) (f y) = K x y
  C : ℝ
  pos : 0 < C
  detect : ∀ x y, ∃ z, dist x y ≤ C * |K x z - K y z|
  mixed : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x z y w, dist x z ≤ δ →
    |(K x w - K x y) - (K z w - K z y)| ≤ ε * dist w y

namespace Kernel
variable (k : Kernel X)

def offset (g : Iso) : Probe :=
  ⟨fun p => k.K (g p.1) p.2 - k.K p.1 p.2,
    (k.cont.comp ((g.continuous.comp continuous_fst).prodMk continuous_snd)).sub k.cont⟩

theorem compact : IsCompact (range k.offset) := by
  let : CompactSpace (family X) := isCompact_iff_compactSpace.mp (family_compact X)
  have hc : Continuous (fun p : family X => k.offset (member p)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have e : Continuous (fun p : family X × X × X => member p.1 p.2.1) :=
      eval.comp (continuous_fst.prodMk continuous_snd.fst)
    exact (k.cont.comp (e.prodMk continuous_snd.snd)).sub (k.cont.comp continuous_snd)
  have he : range (fun p : family X => k.offset (member p)) = range k.offset :=
    (show Function.Surjective (member (X := X)) from represented).range_comp k.offset
  rw [← he]
  exact isCompact_range hc

omit [CompactSpace X] in
theorem faithful : Function.Injective k.offset := by
  intro f g h
  ext x : 1
  obtain ⟨z,hz⟩ := k.detect (f x) (g x)
  have he : k.K (f x) z - k.K x z = k.K (g x) z - k.K x z :=
    DFunLike.congr_fun h (x,z)
  rw [sub_left_inj.mp he,sub_self,abs_zero,mul_zero] at hz
  exact dist_le_zero.mp hz

theorem motion (g : Iso) (x : X) : dist (g x) x ≤ k.C * ‖k.offset g‖ := by
  obtain ⟨z,hz⟩ := k.detect (g x) x
  exact hz.trans (mul_le_mul_of_nonneg_left ((k.offset g).norm_coe_le_norm (x,z)) k.pos.le)

end Kernel

end Motion

end Conjugacy

end Paper
end AncientKRF
end

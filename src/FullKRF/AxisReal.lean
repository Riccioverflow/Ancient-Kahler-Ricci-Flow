import FullKRF.PicComplex
import Mathlib.LinearAlgebra.Center

/-! # Real curvature rows and endomorphisms preserving each two-form -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
namespace AncientKRF.Paper.Isotropic
namespace ComplexStructure
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → V → V → V → ℝ} {P Q : Module.End ℝ V} {a b : V} {r : ℝ}

structure Positive (T : V → V → V → V → ℝ) : Prop where
  alg : IsAlgCurvForm T
  nonneg : ∀ a b, 0 ≤ T a b a b
  pos : ∀ a b, LinearIndependent ℝ ![a,b] → 0 < T a b a b

/-- Skew-adjointness for every two-form in the curvature image.
No compatibility with a background inner product is required. -/
def Compatible (T : V → V → V → V → ℝ) (P : Module.End ℝ V) :=
  ∀ x y u v, T (P x) y u v = -T x (P y) u v

def Squares (P : Module.End ℝ V) := ∀ x : V, P (P x) = -x

theorem Positive.multiple (h : Positive T) (hb : b ≠ 0)
    (hz : T a b a b = 0) : ∃ s : ℝ, s • b = a := by
  by_contra! he
  exact (h.pos a b (linearIndependent_fin2.mpr ⟨hb,he⟩)).ne hz.symm

theorem Positive.small (h : Positive T) [FiniteDimensional ℝ V]
    (W : Submodule ℝ V) (hz : ∀ x ∈ W, ∀ y ∈ W, T x y x y = 0) :
    Module.finrank ℝ W ≤ 1 := by
  rw [finrank_le_one_iff]
  by_cases hn : ∃ b : W, (b : V) ≠ 0
  · obtain ⟨b,hb⟩ := hn
    refine ⟨b,fun a => ?_⟩
    obtain ⟨s,hs⟩ := h.multiple hb (hz a a.property b b.property)
    exact ⟨s,Subtype.ext hs⟩
  push Not at hn
  exact ⟨0,fun a => ⟨0,by rw [zero_smul]; exact Subtype.ext (hn a).symm⟩⟩

theorem Positive.scalar (h : Positive T)
    (he : ∀ x y u v, T (P x) y u v = T x (P y) u v) :
    ∃ s : ℝ, ∀ x : V, P x = s • x := by
  have hd (x : V) : ¬ LinearIndependent ℝ ![x,P x] := by
    intro hi
    have hp := h.pos _ _ hi
    have hm := he x x x (P x)
    rw [h.alg.anti_first (P x) x] at hm
    linarith
  obtain ⟨s,hs⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent hd
  exact ⟨s,fun x => by rw [hs]; rfl⟩

theorem Compatible.power (hp : Compatible T P) (h : Positive T) :
    ∃ s : ℝ, ∀ x : V, P (P x) = s • x := by
  apply h.scalar (P := P.comp P)
  intro x y u v
  rw [LinearMap.comp_apply,LinearMap.comp_apply,hp (P x),hp x,neg_neg]

end ComplexStructure
end AncientKRF.Paper.Isotropic
end

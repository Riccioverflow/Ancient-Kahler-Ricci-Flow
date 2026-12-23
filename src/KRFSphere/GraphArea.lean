import KRFSphere.GraphOpen
import KRFSphere.PatchLimit

/-! # A smooth sphere with positive area density on both disks -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F}

open Complex
variable {p : ℂ →L[ℝ] F} {K : Operator F} {J : StructureMap F}

abbrev Pairing (F : Type*) := Space F → Space F → Space F → ℝ

def area (Ω : Pairing F) (x : ℂ × Jet F) : ℝ :=
  Ω (base x) (liftGraph x.2.2 1) (liftGraph x.2.2 I)

structure Taming (J : StructureMap F) (Ω : Pairing F) : Prop where
  continuous : ∀ x ∈ box F, ContinuousAt (area Ω) x
  linear : ∀ z y, ‖z‖ ≤ 4 → ‖y‖ ≤ 1 → ∀ v, ∃ L : Space F →ₗ[ℝ] ℝ,
    ∀ w, Ω (z,y) v w = L w
  diagonal : ∀ z y, ‖z‖ ≤ 4 → ‖y‖ ≤ 1 → ∀ v, Ω (z,y) v v = 0
  positive : ∀ z y, ‖z‖ ≤ 4 → ‖y‖ ≤ 1 → ∀ v, v ≠ 0 → 0 < Ω (z,y) v (J (z,y) v)

variable {Ω Ω' : Pairing F} {J' : StructureMap F}

theorem Taming.test (h : Taming J Ω) : PositiveTest J (area Ω) := by
  intro z j hz hj hr hi
  refine ⟨h.continuous _ ⟨mem_closedBall_zero_iff.mpr hz,mem_closedBall_zero_iff.mpr hj⟩,?_⟩
  let a := (J (z,j.1) (1,j.2 1)).1
  let v := liftGraph j.2 1
  have hv : v ≠ 0 := fun he => one_ne_zero (congrArg Prod.fst he : (1:ℂ) = 0)
  have hy : ‖j.1‖ ≤ 1 := (norm_fst_le _).trans hj
  have he : J (z,j.1) v = liftGraph j.2 a := by
    apply Prod.ext
    · rfl
    exact sub_eq_zero.mp (hr 1)
  have h₀ : a = a.re • (1:ℂ) + a.im • I := by simp [Complex.real_smul]
  obtain ⟨L,hL⟩ := h.linear _ _ hz hy v
  have h₁ := h.diagonal _ _ hz hy v
  have h₂ := h.positive _ _ hz hy v hv
  rw [hL] at h₁
  rw [he,hL,h₀,map_add,map_smul,map_smul,map_add,map_smul,map_smul,
    show L (liftGraph j.2 1) = 0 from h₁,smul_zero,zero_add,smul_eq_mul] at h₂
  change 0 < Ω (z,j.1) v (liftGraph j.2 I)
  rw [hL]
  exact pos_of_mul_pos_right h₂ hi.le

variable [CompleteSpace F]

theorem tamed_graph (hn : Patch J) (hs : Patch J') (ho : Overlap J J')
    (ha : Taming J Ω) (hb : Taming J' Ω') :
    ∃ X : Graph F, (∀ z, ‖z‖ ≤ 4 → 0 < area Ω (input X.u z)) ∧
      (∀ z, ‖z‖ ≤ 4 → 0 < area Ω' (input X.v z)) :=
  smooth_positive_graph hn hs ho ha.test hb.test

end AncientKRF.Sphere.Dolbeault
end

import KRFSphere.Tension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The sign of the complex orientation of a conformal immersion is constant -/
noncomputable section
open Bundle Manifold Set Filter Module
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection

namespace AncientKRF.Surface
set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {u : ℂ → M}

omit [T2Space M] in
theorem surface_sign (hk : IsKahler g J) (hn : finrank ℝ E = 2)
    (x : M) (v w : TangentSpace 𝓘(ℝ,E) x) (hv : 0 < g.inner x v v)
    (hw : g.inner x w w = g.inner x v v) (ho : g.inner x v w = 0) :
    w = J x v ∨ w = -J x v := by
  let l : Module.Dual ℝ (TangentSpace 𝓘(ℝ,E) x) := (g.inner x v).toLinearMap
  have hl : l ≠ 0 := fun e => hv.ne' (congrArg (fun A => A v) e)
  have hdim : finrank ℝ (LinearMap.ker l) = 1 := by
    have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hl
    have he : finrank ℝ (TangentSpace 𝓘(ℝ,E) x) = 2 := hn
    omega
  have hJ : g.inner x v (J x v) = 0 := by
    have h := hk.orthogonal x v (J x v)
    rw [hk.square,map_neg,g.symm x (J x v) v] at h
    linarith
  have hne : J x v ≠ 0 := by
    intro he
    have h := hk.orthogonal x v v
    rw [he,map_zero] at h
    exact hv.ne h
  let a : LinearMap.ker l := ⟨J x v,hJ⟩
  let b : LinearMap.ker l := ⟨w,ho⟩
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one hdim
    (show a ≠ 0 from fun he => hne (congrArg Subtype.val he)) b
  have he : c • J x v = w := congrArg Subtype.val hc
  rw [← he,map_smul,map_smul,smul_apply,hk.orthogonal] at hw
  change c * (c * g.inner x v v) = g.inner x v v at hw
  have hs : c^2 = 1 := mul_right_cancel₀ hv.ne' (by rwa [sq,mul_assoc,one_mul])
  rw [← he]
  rcases sq_eq_one_iff.mp hs with h|h <;> simp [h]

def Conformal (g : SmoothRiemannianMetric 𝓘(ℝ,E) M) (u : ℂ → M) : Prop :=
  ∀ z, ∃ a : ℝ, 0 < a ∧ ∀ v w : ℂ,
    g.inner (u z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u z v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u z w) = a * ⟪v,w⟫

omit [T2Space M] [FiniteDimensional ℝ E] in
theorem Conformal.nonzero (h : Conformal g u) (z v : ℂ) (hv : v ≠ 0) :
    mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u z v ≠ 0 := by
  intro he
  obtain ⟨a,ha,hm⟩ := h z
  have hh := hm v v
  rw [he,map_zero] at hh
  exact (mul_pos ha (real_inner_self_pos.mpr hv)).ne hh

omit [T2Space M] in
theorem Conformal.sign (h : Conformal g u) (hk : IsKahler g J) (hn : finrank ℝ E = 2) (z : ℂ) :
    let D := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u z
    D Complex.I = J (u z) (D (1:ℂ)) ∨ D Complex.I = -J (u z) (D (1:ℂ)) := by
  obtain ⟨a,ha,hm⟩ := h z
  exact surface_sign hk hn _ _ _ (g.pos _ _ (h.nonzero z 1 one_ne_zero))
    (by rw [hm,hm,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,Complex.norm_I,norm_one])
    (by rw [hm]; simp)

end AncientKRF.Surface
end

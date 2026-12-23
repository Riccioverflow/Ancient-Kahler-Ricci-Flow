import KRFSphere.Tension
import KRFSphere.Liouville
import DifferentialGeometry.Geometry.Manifold.ZeroDifferential
import Mathlib.Topology.Compactification.OnePoint.Basic

/-! # Strict plurisubharmonicity excludes holomorphic spheres -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Sphere
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M} {u : ℂ → M}

open InnerProductSpace
variable {ρ : M → ℝ}

/-- Positivity of the real Hessian trace on every complex line. -/
structure StrictPSH (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (ρ : M → ℝ) : Prop where
  smooth : ContMDiff I 𝓘(ℝ,ℝ) ∞ ρ
  positive : ∀ x (v : TangentSpace I x), v ≠ 0 →
    0 < hessFun g ρ x v v + hessFun g ρ x (J x v) (J x v)

theorem Holomorphic.laplacian (hu : Holomorphic J u) (hk : IsKahler g J) (hr : StrictPSH g J ρ)
    (z : ℂ) : 0 ≤ Laplacian.laplacian (ρ ∘ u) z ∧
      (Laplacian.laplacian (ρ ∘ u) z = 0 → mfderiv 𝓘(ℝ,ℂ) I u z = 0) := by
  rw [laplacian_comp_of_planarTension_eq_zero g hr.smooth
    ((hu.smooth z).of_le (by decide)) (hu.harmonic hk z),hu.cr]
  by_cases h : mfderiv 𝓘(ℝ,ℂ) I u z (1 : ℂ) = 0
  · constructor
    · simp only [h,map_zero,add_zero,le_refl]
    · intro _
      apply ContinuousLinearMap.ext
      intro w
      have he : w.re • (1 : ℂ) + w.im • Complex.I = w := by
        rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
      change mfderiv 𝓘(ℝ,ℂ) I u z w = 0
      rw [← he,map_add,map_smul,map_smul,hu.cr,h,map_zero,smul_zero,smul_zero,add_zero]
  · have hp := hr.positive _ _ h
    exact ⟨hp.le,fun hh => (hp.ne' hh).elim⟩

/-- A bound just on the values of the potential suffices. -/
theorem Holomorphic.constant (hu : Holomorphic J u) (hk : IsKahler g J)
    (hr : StrictPSH g J ρ) {B : ℝ} (hb : ∀ z, ρ (u z) ≤ B) (x y : ℂ) : u x = u y := by
  have hs : ContDiff ℝ 2 (ρ ∘ u) := (hr.smooth.comp hu.smooth).contDiff.of_le (by decide)
  have hl := subharmonic_le hs (fun z => (hu.laplacian hk hr z).1) hb
  have he : ρ ∘ u = fun _ => ρ (u 0) :=
    funext fun z => le_antisymm (hl 0 z) (hl z 0)
  have hz (z : ℂ) : mfderiv 𝓘(ℝ,ℂ) I u z = 0 :=
    (hu.laplacian hk hr z).2 (by rw [he,InnerProductSpace.laplacian_const]; rfl)
  have hc : IsLocallyConstant u := by
    apply (IsLocallyConstant.iff_eventually_eq u).mpr
    intro a
    exact eventually_eq_of_mfderiv_eq_zero_on_open isOpen_univ hu.smooth.continuous.continuousOn
      (fun z _ => (hu.smooth z).mdifferentiableAt (by decide)) (fun z _ => hz z) (mem_univ a)
  exact hc.apply_eq_of_preconnectedSpace x y

/-- The affine line is dense in the sphere. Holomorphicity at the missing
point is unnecessary for this direction, and branch points are allowed. -/
theorem no_sphere (hk : IsKahler g J) (hr : StrictPSH g J ρ)
    {v : OnePoint ℂ → M} (hv : Continuous v)
    (hu : Holomorphic J (fun z : ℂ => v (z : OnePoint ℂ))) (p q : OnePoint ℂ) : v p = v q := by
  obtain ⟨B,hB⟩ := (isCompact_range (hr.smooth.continuous.comp hv)).bddAbove
  have hb (z : ℂ) : ρ (v (z : OnePoint ℂ)) ≤ B := hB (mem_range_self (z : OnePoint ℂ))
  have he : v = fun _ => v ((0 : ℂ) : OnePoint ℂ) :=
    OnePoint.denseRange_coe.equalizer hv continuous_const
      (funext fun z : ℂ => hu.constant hk hr hb z 0)
  rw [he]

end AncientKRF.Sphere
end

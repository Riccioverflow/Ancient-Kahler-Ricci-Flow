import KRFSurface.Sign
import KRFSurface.Pole
import Mathlib.Topology.Compactification.OnePoint.Basic

/-! # Conjugate the affine parameter if needed -/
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

theorem orient_chart_at (hk : IsKahler g J) (hn : finrank ℝ E = 2)
    (e : OnePoint ℂ ≃ₜ M)
    (hu : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ (fun z : ℂ => e z))
    (h : Conformal g (fun z : ℂ => e z)) (hpole : PoleChart (E := E) e) :
    ∃ f : OnePoint ℂ ≃ₜ M, f (0:ℂ) = e (0:ℂ) ∧ Sphere.Holomorphic J (fun z : ℂ => f z) ∧
      Conformal g (fun z : ℂ => f z) ∧ PoleChart (E := E) f := by
  rcases h.sign hk hn 0 with hp | hm
  · exact ⟨e,rfl,h.cr_of_zero hk hn hu hp,h,hpole⟩
  let C : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  let u (z : ℂ) := e z
  let v := u ∘ C
  let f := Complex.conjCLE.toHomeomorph.onePointCongr.trans e
  have hc : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ C := C.contDiff.contMDiff
  have hv : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ v := hu.comp hc
  have hd (z w : ℂ) : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) v z w =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u (C z) (C w) := by
    unfold v
    rw [mfderiv_comp_apply z (hu.mdifferentiableAt (by decide)) (hc.mdifferentiableAt (by decide)),
      mfderiv_eq_fderiv,C.fderiv]
    rfl
  have hconf : Conformal g v := by
    intro z
    obtain ⟨a,ha,hz⟩ := h (C z)
    refine ⟨a,ha,fun x y => ?_⟩
    rw [hd,hd]
    exact (hz (C x) (C y)).trans (congrArg (a * ·) (Complex.conjLIE.inner_map_map x y))
  have h0 : f (0:ℂ) = e (0:ℂ) := by
    change e (C 0) = e (0:ℂ)
    rw [map_zero C]
  refine ⟨f,h0,hconf.cr_of_zero hk hn hv ?_,hconf,hpole.conjugate⟩
  have hI : C Complex.I = -Complex.I := Complex.conj_I
  have h1 : C 1 = 1 := map_one (starRingEnd ℂ)
  change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) v 0 Complex.I = J (u (C 0)) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) v 0 (1:ℂ))
  rw [hd,hd,hI,h1,map_zero]
  exact (map_neg (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u 0) Complex.I).trans
    ((congrArg Neg.neg hm).trans (neg_neg _))

theorem orient_chart (hk : IsKahler g J) (hn : finrank ℝ E = 2)
    (e : OnePoint ℂ ≃ₜ M)
    (hu : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ (fun z : ℂ => e z))
    (h : Conformal g (fun z : ℂ => e z)) (hpole : PoleChart (E := E) e) :
    ∃ f : OnePoint ℂ ≃ₜ M, Sphere.Holomorphic J (fun z : ℂ => f z) ∧
      Conformal g (fun z : ℂ => f z) ∧ PoleChart (E := E) f := by
  obtain ⟨f,_,hf⟩ := orient_chart_at hk hn e hu h hpole
  exact ⟨f,hf⟩

end AncientKRF.Surface
end

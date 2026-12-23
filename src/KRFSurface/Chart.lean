import KRFSurface.Reciprocal
import KRFSurface.Pole
import DifferentialGeometry.Geometry.Metric.Sphere.Isometry.OrthogonalAction
import KRFSurface.Round
import Mathlib.Topology.Compactification.OnePoint.Basic

/-! # The affine chart of the Riemann sphere with its round metric -/
noncomputable section
open Bundle Manifold Metric Module Set
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry

open DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction

namespace AncientKRF.Surface
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "A" => EuclideanSpace ℝ (Fin 3)

theorem conformal_chart_at (q : TwoSphere) :
    ∃ e : OnePoint ℂ ≃ₜ TwoSphere, e (0:ℂ) = q ∧
      ContMDiff 𝓘(ℝ,ℂ) (𝓡 2) ∞ (fun z : ℂ => e z) ∧
      PoleChart (E := EuclideanSpace ℝ (Fin 2)) e ∧
      ∀ z : ℂ, ∃ a : ℝ, 0 < a ∧ ∀ v w : ℂ,
        roundInner (n := 2) (e z) (mfderiv 𝓘(ℝ,ℂ) (𝓡 2) (fun y : ℂ => e y) z v)
          (mfderiv 𝓘(ℝ,ℂ) (𝓡 2) (fun y : ℂ => e y) z w) = a * ⟪v,w⟫ := by
  let p : TwoSphere := ⟨-(q:A),by
    rw [mem_sphere_zero_iff_norm,norm_neg]
    exact norm_eq_of_mem_sphere q⟩
  have hp : ‖(p : A)‖ = 1 := norm_eq_of_mem_sphere p
  let U := (ℝ ∙ (p : A))ᗮ
  let b := (stdOrthonormalBasis ℝ ℂ).reindex (finCongr Complex.finrank_real_complex)
  let W : ℂ ≃ₗᵢ[ℝ] U := b.repr.trans
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (ne_zero_of_mem_unit_sphere p)).repr.symm
  let L : ℂ →L[ℝ] A := U.subtypeL.comp W.toContinuousLinearMap
  let c : ℂ → TwoSphere := (stereographic hp).symm ∘ W
  have hc : Topology.IsEmbedding c :=
    (isOpenEmbedding_stereographic_symm hp).isEmbedding.comp W.toHomeomorph.isEmbedding
  have hr : Set.range c = {p}ᶜ := by
    rw [show c = (stereographic hp).symm ∘ W by rfl, Function.Surjective.range_comp W.surjective]
    exact range_stereographic_symm hp p.property
  let e := OnePoint.equivOfIsEmbeddingOfRangeEq p c hc hr
  have hs : ContMDiff 𝓘(ℝ,ℂ) (𝓡 2) ∞ c := by
    have h : ContDiff ℝ ∞ (stereoInvFunAux (p : A) ∘ L) :=
      contDiff_stereoInvFunAux.comp L.contDiff
    exact h.contMDiff.codRestrict_sphere (n := 2)
      (fun x => stereoInvFunAux_mem hp (W x).property)
  have hd (z v : ℂ) : dIncl (n := 2) (c z) (mfderiv 𝓘(ℝ,ℂ) (𝓡 2) c z v) =
      fderiv ℝ (stereoInvFunAux (p : A)) (L z) (L v) := by
    have h0 : MDifferentiableAt (𝓡 2) 𝓘(ℝ,A) ((↑) : TwoSphere → A) (c z) :=
      contMDiff_coe_sphere.mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have h1 := mfderiv_comp_apply z h0 (hs.mdifferentiableAt (by decide)) v
    change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,A) (stereoInvFunAux (p : A) ∘ L) z v = _ at h1
    have h2 : DifferentiableAt ℝ (stereoInvFunAux (p : A)) (L z) :=
      (contDiff_stereoInvFunAux (m := ∞)).differentiable (by simp) _
    rw [mfderiv_eq_fderiv,fderiv_comp z h2 L.differentiableAt,L.fderiv] at h1
    exact h1.symm
  have hcf : Conformal (roundMetric (n := 2) (E := A)) c := by
    refine fun z => ⟨(4 / (‖W z‖ ^ 2 + 4))^2,by positivity,?_⟩
    intro v w
    rw [roundMetric_inner,hd,hd]
    exact (stereo_inner hp (W z) (W v) (W w)).trans (congrArg (_ * ·) (W.inner_map_map v w))
  refine ⟨e,?_,hs,?_,hcf⟩
  · apply Subtype.ext
    change stereoInvFunAux (p:A) (W 0) = (q:A)
    simp [stereoInvFunAux_apply,p]
  let C : ℂ →L[ℝ] ℂ := -Complex.conjCLE.toContinuousLinearMap
  have hC (v : ℂ) (hv : v ≠ 0) : C v ≠ 0 :=
    neg_ne_zero.mpr (fun h => hv (Complex.conjCLE.injective (h.trans (map_zero Complex.conjCLE).symm)))
  let r := sphereDiffeo (n := 2) (LinearIsometryEquiv.neg ℝ (E := A))
  have hs' : ContMDiff 𝓘(ℝ,ℂ) (𝓡 2) ∞ (c ∘ C) := hs.comp C.contDiff.contMDiff
  refine ⟨r ∘ (c ∘ C),r.contMDiff.comp hs',?_,?_,fun _ hz => stereo_reciprocal hp W hz⟩
  · intro z v hv
    rw [mfderiv_comp_apply z (r.contMDiff.mdifferentiableAt (by decide))
      (hs'.mdifferentiableAt (by decide))]
    have hi : Function.Injective (mfderiv (𝓡 2) (𝓡 2) r ((c ∘ C) z)) :=
      (r.mfderivToContinuousLinearEquiv (by decide) _).injective
    exact fun h => pre_linear hs hcf.nonzero C hC z v hv (hi (h.trans (map_zero _).symm))
  · change r (c (C 0)) = p
    rw [map_zero]
    apply Subtype.ext
    change -stereoInvFunAux (p : A) (W 0) = (p : A)
    simp [stereoInvFunAux_apply]

theorem conformal_chart :
    ∃ e : OnePoint ℂ ≃ₜ TwoSphere,
      ContMDiff 𝓘(ℝ,ℂ) (𝓡 2) ∞ (fun z : ℂ => e z) ∧
      PoleChart (E := EuclideanSpace ℝ (Fin 2)) e ∧
      ∀ z : ℂ, ∃ a : ℝ, 0 < a ∧ ∀ v w : ℂ,
        roundInner (n := 2) (e z) (mfderiv 𝓘(ℝ,ℂ) (𝓡 2) (fun y : ℂ => e y) z v)
          (mfderiv 𝓘(ℝ,ℂ) (𝓡 2) (fun y : ℂ => e y) z w) = a * ⟪v,w⟫ := by
  obtain ⟨q⟩ := (inferInstance : Nonempty TwoSphere)
  obtain ⟨e,_,h⟩ := conformal_chart_at q
  exact ⟨e,h⟩

end AncientKRF.Surface
end

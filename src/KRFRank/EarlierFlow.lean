import KRFExperiment.Flow

/-! # Ending an ancient solution at an earlier slice -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.SolutionBasic

namespace AncientKRF.AncientFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {J : TangentJ I M} {κ b : ℝ} {F : AncientFlow I M}

def endingAt (F : AncientFlow I M) (hb : b ≤ 0) : AncientFlow I M where
  S := ⟨fun t => F.S.metric (b+t)⟩
  complete := fun t ht => F.complete _ (add_nonpos hb ht)
  smooth := by
    let φ := fun p : ℝ × M => (b+p.1,p.2)
    have hh : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t : ℝ => b+t) :=
      (contDiff_const.add contDiff_id).contMDiff
    have hf : ContMDiff (𝓘(ℝ,ℝ).prod I) (𝓘(ℝ,ℝ).prod I) ∞ φ :=
      (hh.comp contMDiff_fst).prodMk contMDiff_snd
    have hm : MapsTo φ (Iic 0 ×ˢ (univ : Set M)) (Iic 0 ×ˢ univ) :=
      fun _ hp => ⟨add_nonpos hb hp.1,trivial⟩
    exact ContMDiffOn.comp F.smooth hf.contMDiffOn hm
  equation := by
    intro t ht x u v
    have hf : HasDerivWithinAt (fun s : ℝ => b+s) 1 (Iic 0) t :=
      ((hasDerivAt_id' t).const_add b).hasDerivWithinAt
    have he := (F.equation (b+t) (add_nonpos hb ht) x u v).scomp t hf
      (fun _ hs => add_nonpos hb hs)
    rw [one_smul] at he
    exact he

theorem endingAt_metric (F : AncientFlow I M) (hb : b ≤ 0) (t : ℝ) :
    (F.endingAt hb).S.metric t = F.S.metric (b+t) := rfl

theorem KappaSolution.endingAt (h : F.KappaSolution J κ) (hb : b ≤ 0) :
    (F.endingAt hb).KappaSolution J κ := by
  obtain ⟨C,hC,hbnd⟩ := h.bounded
  exact ⟨fun _ ht => h.kahler _ (add_nonpos hb ht),fun _ ht => h.bk _ (add_nonpos hb ht),
    ⟨C,hC,fun _ ht => hbnd _ (add_nonpos hb ht)⟩,fun _ ht => h.nc _ (add_nonpos hb ht)⟩

end AncientKRF.AncientFlow
end

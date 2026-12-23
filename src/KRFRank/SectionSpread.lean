import KRFRank.SectionAnnulus
import KRFRank.SectionOpen

/-! # Bringing strict positivity across a smooth annulus at the terminal time -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 680000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open Filter Set DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
open scoped Topology
variable [SigmaCompactSpace M] {F : AncientFlow I M} {t a c : ℝ}

open DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.Geometry.Operator.Family
open DifferentialGeometry.Analysis.TimeInterval

local notation "Iᵣ" => 𝓘(ℝ,ℝ)


theorem spread_annulus (hk : F.Kahler J) (hd : Module.finrank ℝ E = 4)
    (hp : ∀ s < 0, ∀ z : M, ∀ y w, 0 ≤ difference (paperRm (F.S.metric s) z) (J z) y w)
    (ht : t < 0) (ha : a < t) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    {ρ : M → ℝ} (hρ : ContMDiff I Iᵣ ∞ ρ) {r R : ℝ} (hr : r < R)
    (hK : IsCompact {x : M | r ≤ ρ x ∧ ρ x ≤ R})
    (hgrad : ∀ g : SmoothRiemannianMetric I M,
       ∀ x ∈ {x : M | r ≤ ρ x ∧ ρ x ≤ R}, gradientFun g ρ x ≠ 0)
    (hl : ∀ s ∈ Icc a t, ∀ z, ρ z = r → SectionLower (F.S.metric s) J z η)
    {y : M} (hyr : r ≤ ρ y) (hyR : ρ y < R) : SectionPositive (F.S.metric t) J y := by
  let K := {x : M | r ≤ ρ x ∧ ρ x ≤ R}
  have hT := sub_pos.mpr ha
  obtain ⟨f,hf,h0,hb,ho,hp',he⟩ := annulus_test (a := a) F hT
    (by rw [sub_add_cancel]; exact ht) hη hρ hr hK hgrad
  let u (s : ℝ) (x : M) := f (s-a) x
  have hu : Continuous (fun q : ℝ × M => u q.1 q.2) :=
    hf.continuous.comp (show Continuous (fun q : ℝ × M => (q.1-a,q.2)) by fun_prop)
  have hshift {s : ℝ} (hs : s ∈ Icc a t) : s-a ∈ Icc 0 (t-a) :=
    ⟨sub_nonneg.mpr hs.1,by linarith only [hs.2]⟩
  have hcap (s : ℝ) (hs : s ∈ Icc a t) (x : M) (hx : x ∈ K) : u s x ≤ 1 :=
    (hb _ (hshift hs) x hx).le.trans hη'
  have hsub (s : ℝ) (hs : s ∈ Icc a t) (x : M) (hx : x ∈ K) (hux : 0 < u s x)
      (hbad : ¬ SectionLower (F.S.metric s) J x (u s x)) :
      a < s ∧ K ∈ 𝓝 x ∧ ContMDiff I Iᵣ ∞ (u s) ∧
        ∃ d, HasDerivAt (fun q => u q x) d s ∧
          d < laplacian (leviCivitaConnection (F.S.metric s)) (F.S.metric s) (u s) x := by
    have hxs := hshift hs
    have hat : a < s := lt_of_le_of_ne hs.1 (by
      rintro rfl
      exact hux.not_ge (by simpa only [u,sub_self] using h0 x hx))
    have hxr : r < ρ x := lt_of_le_of_ne hx.1 fun h =>
      hbad ((hl s hs x h.symm).mono (hb _ hxs x hx).le)
    have hxR : ρ x < R := lt_of_le_of_ne hx.2 fun h => hux.not_ge (ho _ hxs x hx h)
    have hn : K ∈ 𝓝 x :=
      hρ.continuous.continuousAt.preimage_mem_nhds (Icc_mem_nhds hxr hxR)
    have hdx : ContMDiff Iᵣ Iᵣ ∞ (fun s => f s x) := hf.comp
      (show ContMDiff Iᵣ (𝓘(ℝ,ℝ).prod I) ∞ (fun q => (q,x)) from contMDiff_id.prodMk contMDiff_const)
    have hder := (contMDiff_iff_contDiff.mp hdx).differentiable (by simp) (s-a)
    have hq := he _ hxs x hx
    rw [parabolicOperatorWithDrift,shifted_heat,sub_add_cancel,
      hder.hasDerivAt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hT).uniqueDiffWithinAt hxs)] at hq
    refine ⟨hat,hn,hf.comp
      (show ContMDiff I (𝓘(ℝ,ℝ).prod I) ∞ (fun z => (s-a,z)) from contMDiff_const.prodMk contMDiff_id),_,
      hder.hasDerivAt.comp_sub_const s a,?_⟩
    unfold u at hux ⊢
    linarith only [hq,hux]
  exact ⟨_,hp' _ ⟨hyr,hyR.le⟩ hyR,
    section_comparison hk hd hp hK ht hu hcap hsub t ⟨ha.le,le_rfl⟩ _ ⟨hyr,hyR.le⟩⟩

end AncientKRF.TwoPlanes
end

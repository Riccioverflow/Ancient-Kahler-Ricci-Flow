import KRFRank.SectionMax
import KRFRank.SectionTime
import KRFRank.SectionLaplacian
import KRFRank.SectionReaction

/-! # Strict subsolution comparison for positive sectional curvature -/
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

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open Filter Set DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
open scoped Topology
variable [SigmaCompactSpace M] {F : AncientFlow I M} {t a c : ℝ}


/-- A smooth scalar barrier may be compared with all the two-line tests
simultaneously. The differential inequality is needed only at points at
which the comparison could fail. -/
theorem section_comparison (hk : F.Kahler J) (hd : Module.finrank ℝ E = 4)
    (hp : ∀ s < 0, ∀ x : M, ∀ y z, 0 ≤ difference (paperRm (F.S.metric s) x) (J x) y z)
    {K : Set M} (hK : IsCompact K) {b : ℝ} (ht : b < 0)
    {f : ℝ → M → ℝ} (hf : Continuous (fun p : ℝ × M => f p.1 p.2))
    (hcap : ∀ s ∈ Icc a b, ∀ x ∈ K, f s x ≤ 1)
    (hsub : ∀ s ∈ Icc a b, ∀ x ∈ K, 0 < f s x →
      ¬ SectionLower (F.S.metric s) J x (f s x) →
      a < s ∧ K ∈ 𝓝 x ∧ ContMDiff I 𝓘(ℝ,ℝ) ∞ (f s) ∧
      ∃ d, HasDerivAt (fun r => f r x) d s ∧
        d < laplacian (leviCivitaConnection (F.S.metric s)) (F.S.metric s) (f s) x) :
    ∀ s ∈ Icc a b, ∀ x ∈ K, SectionLower (F.S.metric s) J x (f s x) := by
  intro s hs z hz
  by_contra hbad
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let P := Icc a b × K
  have h₁ : Continuous (fun q : P => q.1.val) := continuous_subtype_val.comp continuous_fst
  have h₂ : Continuous (fun q : P => q.2.val) := continuous_subtype_val.comp continuous_snd
  obtain ⟨c,hc,⟨⟨r,hr⟩,⟨p,hp'⟩⟩,u,v,hw,hm,hmax⟩ :=
    section_max hk (hf.comp (h₁.prodMk h₂)) h₁ h₂ (fun q => q.1.property.2.trans ht.le)
      (p := (⟨s,hs⟩,⟨z,hz⟩)) hbad
  change weight (F.S.metric r) p u v = 1 at hw
  change testValue (F.S.metric r) J p u v = c - f r p at hm
  have hneg := hr.2.trans_lt ht
  have hD := hp r hneg p
  have hfail : ¬SectionLower (F.S.metric r) J p (f r p) := by
    intro h
    have hu := h u v
    rw [hw,hm,one_pow,mul_one] at hu
    linarith only [hu,hc]
  have hpos : 0 < f r p := lt_of_not_ge fun h => hfail ((lower_zero hD).mono h)
  obtain ⟨har,hn,hsp,d,hder,hl⟩ := hsub r hr p hp' hpos hfail
  have hmx (l : ℝ) (h : l ∈ Icc a r) (y : M) (hy : y ∈ K) :
      ∀ i j, testValue (F.S.metric l) J y i j ≤ (c-f l y)*weight (F.S.metric l) y i j ^ 2 :=
    hmax (⟨l,h.1,h.2.trans hr.2⟩,⟨y,hy⟩)
  have hc' := sub_pos.mpr ((hcap r hr p hp').trans_lt hc)
  have hrt : r ∈ Icc a r := ⟨har.le,le_rfl⟩
  have he := value_time hk hneg har hder hc' hw hm (fun l h => hmx l h p hp')
  have hg := value_lap_bound (hk r hneg.le) (F.complete r hneg.le) hsp hw hm
    (eventually_mem_set.mpr hn |>.mono (fun y hy => hmx r hrt y hy))
  have hq := value_reaction (hk r hneg.le) hd hD hc' hw hm (hmx r hrt p hp')
  dsimp only at he
  linarith only [he,hg,hq,hl]

end AncientKRF.TwoPlanes
end

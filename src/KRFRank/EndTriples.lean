import KRFRank.TripleSpectrum

/-! # The ordered pair of slow weights at both extrema -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable [ConnectedSpace M]


open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
open MeasureTheory EntropyRigidity
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure (𝓡 n) M

variable [CompactSpace M] {m d e : ℕ} {p q : M} {r : ℝ}


open Newton
variable [NeZero n] {h : StrictShrinker G J f} {L : List ℝ} {S : Finset M}
variable {x y : M} {a b t : ℝ} {H : FastSlice h p q r}

theorem RankFourPoint.end_triples (D : RankFourPoint H x a b) (hn : n = 6) :
    ∃ l s, a ≤ l ∧ l < s ∧ s < r ∧ a ≤ r-s ∧
      Triple G p r l s ∧ Triple G q (-r) (s-r) (l-r) := by
  obtain ⟨_,ht,_,hns,_⟩ := D.middle_six hn
  obtain ⟨_,_,_,u⟩ := h.triple hn p
  obtain ⟨hz,_,hr,_,_⟩ := H.simple_fast D.critical D.lower D.upper D.rank
  obtain ⟨k,l,h₁⟩ := u.relabel (by rw [hr]; decide)
  have hne : k ≠ l := by
    intro e
    apply hns
    refine ⟨l,fun w c hu hw he => ?_⟩
    rcases (h₁.mem (unit_nonzero hu) hw).resolve_left he with h|h
    · exact h.trans e
    exact h
  obtain ⟨l,s,hls,hp⟩ : ∃ l s, l < s ∧ Triple G p r l s := by
    rcases hne.lt_or_gt with he|he
    · exact ⟨k,l,he,h₁⟩
    exact ⟨l,k,he,h₁.flip⟩
  have hb (t) (hu : 0 < Module.finrank ℝ (weightSpace G p t)) (hne : t ≠ r) :
      a ≤ t ∧ t < r ∧ 0 < Module.finrank ℝ (weightSpace G q (t-r)) ∧ a ≤ r-t := by
    obtain ⟨w,hw,hv⟩ := unit_of_weight_rank hu
    have hpos := (hv.endpoint_signs hw h.soliton h.kahler H.lower).1 (fun y => (H.range y).1)
    have hh := hpos.lt_of_ne (fun e => unit_nonzero hw (weight_zero_of_rank hz w (by rwa [e])))
    have hl := (abs_le.mp (H.bound p w t (unit_nonzero hw) hv)).2.lt_of_ne hne
    obtain ⟨v,hv',hw'⟩ := H.complement hw hv hh hl
    have hi := weight_rank_pos hv' hw'
    have h₀ := ht.bound H.lower hu hh.ne'
    have h₂ := ht.bound H.upper hi (sub_neg.mpr hl).ne
    rw [abs_of_pos hh] at h₀
    rw [abs_of_neg (sub_neg.mpr hl),neg_sub] at h₂
    exact ⟨h₀,hl,hi,h₂⟩
  obtain ⟨he,he'⟩ := hp.simple hr
  obtain ⟨hl,_,hc,_⟩ := hb l hp.swap.first he
  obtain ⟨_,hs,hc',hh⟩ := hb s hp.right he'
  obtain ⟨_,_,_,u⟩ := h.triple hn q
  obtain ⟨v,hv,hw⟩ := H.last
  obtain ⟨c,d,hq⟩ := u.relabel (weight_rank_pos hv hw)
  have hl' := D.pos.trans_le hl
  have hs' := hl'.trans hls
  have h₀ := hq.adjoin (by linarith only [hl']) hc
  have h₂ := hq.adjoin (by linarith only [hs']) hc'
  refine ⟨l,s,hl,hls,hs,hh,hp,?_⟩
  rcases h₀ with e|e <;> rcases h₂ with g|g
  · linarith only [e,g,hls]
  · rw [e,g]; exact hq.flip
  · rwa [e,g]
  linarith only [e,g,hls]


end Soliton
end AncientKRF
end

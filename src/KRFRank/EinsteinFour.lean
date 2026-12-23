import KRFRank.HolParallel
import KRFRank.HolEinstein
import KRFRank.RankFourPositive

/-! # Theorem 3.3 in dimension four with arbitrarily early Einstein slices -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}


open TwoPlanes

open Symmetry

theorem AncientFlow.KappaSolution.constantHol_four [CompactSpace M]
    (h : F.KappaSolution J κ) (hd : n = 4) {t l : ℝ} (ht : t ≤ 0)
    (he : Einstein (F.S.metric t) l)
    (hs : ∀ x : M, ∀ u v : TangentSpace (𝓡 n) x,
      (F.S.metric t).inner x u u = 1 → (F.S.metric t).inner x v v = 1 →
      (F.S.metric t).inner x u v = 0 → 0 < paperRm (F.S.metric t) x u v u v) :
    ConstantHol (F.S.metric t) J (2*l/3) := by
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 4 := by simpa using hd
  let : NeZero n := ⟨by omega⟩
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by omega⟩
  have hk := h.kahler t ht
  have hl : 0 < l := by
    let x : M := Classical.arbitrary M
    obtain ⟨e,he'⟩ := exists_adapted hk hm x
    have hu : (F.S.metric t).inner x (e 0) (e 0) = 1 := by simpa using he'.orth 0 0
    have hu' : e 0 ≠ 0 := by intro hz; simp [hz] at hu
    have hp := h.compact_ricci_positive t ht x _ hu'
    rwa [he x,hu,mul_one] at hp
  apply he.hol_constant ht h.kahler hm hl
  intro x a b hb
  rw [(hk.identities x).b_sectional]
  have ha : (F.S.metric t).inner x a a = 1 := by simpa using hb.orth 0 0
  have hb' : (F.S.metric t).inner x b b = 1 := by simpa using hb.orth 2 2
  exact add_pos (hs x a b ha hb' (by simpa using hb.orth 0 2))
    (hs x a (J x b) ha ((hk.orthogonal _ _ _).trans hb') (by simpa using hb.orth 0 3))

theorem AncientFlow.KappaSolution.parallel_of_einstein_four (h : F.KappaSolution J κ)
    (hd : n = 4) {t l : ℝ} (ht : t < 0) (he : Einstein (F.S.metric t) l) :
    ParallelCurvature (F.S.metric t) := by
  by_cases hh : Classification F J
  · exact hh.parallel ht.le
  obtain ⟨hc,hs⟩ := h.positive_of_failure_four hd hh
  let : NeZero n := ⟨by omega⟩
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 4 := by simpa using hd
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by omega⟩
  exact (h.constantHol_four hd ht.le he (hs t ht)).parallel
    (h.kahler t ht.le) (F.complete _ ht.le)

theorem AncientFlow.KappaSolution.theorem_3_3_of_einstein_four (h : F.KappaSolution J κ)
    (hd : n = 4) (he : ∀ t ≤ (0:ℝ), ∃ s ≤ t, ∃ l, Einstein (F.S.metric s) l) :
    Classification F J := by
  apply h.classification_iff_parallel_past.mpr
  intro t ht
  obtain ⟨s,hs,l,hl⟩ := he (t-1) (by linarith)
  exact ⟨s,by linarith,h.parallel_of_einstein_four hd (by linarith) hl⟩

end AncientKRF
end

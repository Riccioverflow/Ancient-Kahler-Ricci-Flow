import KRFRank.ScalarEinstein
import KRFRank.EinsteinFour

/-! # A scalar curvature criterion on every Kähler surface κ-solution -/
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

open DifferentialGeometry.Geometry.Operator Symmetry

theorem AncientFlow.KappaSolution.parallel_of_scalar_four (h : F.KappaSolution J κ)
    (hd : n = 4) {t : ℝ} (ht : t < 0)
    (hz : ∀ y, gradientFun (F.S.metric t) (F.S.scalar t) y = 0) :
    ParallelCurvature (F.S.metric t) := by
  by_cases hh : Classification F J
  · exact hh.parallel ht.le
  obtain ⟨hc,hs⟩ := h.positive_of_failure_four hd hh
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 4 := by simpa using hd
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by omega⟩
  have hb (x : M) (a b : TangentSpace (𝓡 n) x)
      (he : Adapted (F.S.metric t) J x ![a,J x a,b,J x b]) :
      0 < bisec (paperRm (F.S.metric t) x) (J x) a b := by
    have hk := h.kahler _ ht.le
    rw [(hk.identities x).b_sectional]
    have ha : (F.S.metric t).inner x a a = 1 := by simpa using he.orth 0 0
    have hb' : (F.S.metric t).inner x b b = 1 := by simpa using he.orth 2 2
    exact add_pos (hs t ht x a b ha hb' (by simpa using he.orth 0 2))
      (hs t ht x a (J x b) ha ((hk.orthogonal _ _ _).trans hb') (by simpa using he.orth 0 3))
  obtain ⟨l,hl⟩ := einstein_of_scalar h.kahler hm ht.le hz hb
  exact h.parallel_of_einstein_four hd ht hl

theorem AncientFlow.KappaSolution.parallel_iff_scalar_four (h : F.KappaSolution J κ)
    (hd : n = 4) {t : ℝ} (ht : t < 0) :
    ParallelCurvature (F.S.metric t) ↔
      ∀ y, gradientFun (F.S.metric t) (F.S.scalar t) y = 0 := by
  refine ⟨?_,h.parallel_of_scalar_four hd ht⟩
  intro hp y
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 4 := by simpa using hd
  obtain ⟨e,he⟩ := exists_adapted (h.kahler _ ht.le) hm y
  exact he.scalar_of_parallel hm (hp y)

theorem AncientFlow.KappaSolution.classification_iff_scalar_four (h : F.KappaSolution J κ)
    (hd : n = 4) :
    Classification F J ↔
      ∀ t ≤ (0:ℝ), ∃ a ≤ t, ∀ y, gradientFun (F.S.metric a) (F.S.scalar a) y = 0 := by
  constructor
  · intro hc t ht
    have ha : t-1 < 0 := by linarith
    exact ⟨t-1,by linarith,(h.parallel_iff_scalar_four hd ha).mp (hc.parallel ha.le)⟩
  intro hs
  apply h.classification_iff_parallel_past.mpr
  intro t ht
  obtain ⟨a,ha,hg⟩ := hs (t-1) (by linarith)
  exact ⟨a,by linarith,h.parallel_of_scalar_four hd (by linarith) hg⟩

end AncientKRF
end

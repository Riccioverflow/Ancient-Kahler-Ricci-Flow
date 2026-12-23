import KRFPropagation.Slab
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.LocalRicciBound

/-! # Local Ricci control on a compact interval for an arbitrary complete ancient flow -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Paper.Orthogonal


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

open Filter Set Harnack Harnack.Jets Harnack.Height
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Family
open scoped Topology
variable {S : SolutionFamily (I := I) (M := M)} {x : M} {f k : ℝ → M → ℝ}
  {a b c t A D L : ℝ}

open DifferentialGeometry.RicciFlow
open scoped ENNReal
variable [I.Boundaryless] [T2Space M] [CompleteSpace E] [SigmaCompactSpace M]
  {F : AncientFlow I M} {o : M}

variable [NeZero (Module.finrank ℝ E)]

theorem distance_support (F : AncientFlow I M) (o : M) (a : ℝ) (hb : b < 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc a b, ∀ x, 1 ≤ radius F.S o t x →
      ∃ φ, Raw F.S (radius F.S o) 1 A t x φ := by
  obtain ⟨K,hK,hRic⟩ := exists_ricci_bound_on_distance_ball_on_compact F.S F.onPast
    (isCompact_Icc (a := a) (b := b)) (fun _ h => h.2.trans hb.le)
    (fun s h => F.complete s (h.2.trans hb.le)) o 1
  refine ⟨2 * (Module.finrank ℝ E : ℝ) *
    DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound ^ 2 + K,
    by positivity,?_⟩
  intro t ht' x hx
  have ht := ht'.2.trans_lt hb
  obtain ⟨φ,he,hs,hd',hg,hg',hu,hl⟩ :=
    exists_distance_upper_support_of_ricci_le_on_ball F.S F.onPast
      (t := t) ht (F.complete t ht.le) o zero_lt_one hK
      (fun y hy v => le_trans (le_abs_self _) (hRic t ht' y hy.le v)) x hx
  have hp : 0 < φ t x := by rw [he]; exact zero_lt_one.trans_le hx
  have aux (s : ℝ) (y : M) (hpos : 0 < φ s y)
      (hup : riemannianEDistOf (F.S.metric s) o y ≤ ENNReal.ofReal (φ s y)) :
      radius F.S o s y ≤ φ s y :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hup).trans_eq (ENNReal.toReal_ofReal hpos.le)
  refine ⟨φ,he,?_,?_,⟨⟨hg,hg'⟩,hd'.hasDerivAt,rfl⟩,?_,?_⟩
  · filter_upwards [hs,hg.self_of_nhds.continuousAt.eventually (lt_mem_nhds hp)]
      with y hy hy'
    exact aux t y hy' (hy t)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (hd'.continuousAt.eventually
      (lt_mem_nhds hp))] with s hh
    exact aux s x hh (hs.self_of_nhds s)
  · exact hu.le.trans_eq (by norm_num)
  · refine le_trans ?_ hl
    nlinarith [sq_nonneg DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound]

end AncientKRF.Paper.Orthogonal
end

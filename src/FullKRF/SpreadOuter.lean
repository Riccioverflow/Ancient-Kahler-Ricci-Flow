import FullKRF.SpreadTest
import FullKRF.SpreadNormalize

/-! # A strict parabolic lower test across the annulus -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M}

namespace ScalarSpread
open RealPropagation
open Propagation
open Harnack hiding clock penalty
open Harnack.Height Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 1100000
variable [SigmaCompactSpace M] {F : AncientFlow I M} {K a b L B T : ℝ}

variable {q w P Z A c : ℝ} {N : ℕ}

private theorem dominated {u v : ℝ} (hu : u ≤ v) :
    2 + -1*(1+(v-1)^4) ≤ cut u := by
  exact le_trans (by linarith [dominates hu] : _ ≤ 2-profile u) (le_max_left _ _)

omit [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] in
private theorem level_le {d : ℝ → M → ℝ} (hp : 0 ≤ P) (h : d t x ≤ f t x) :
    level P a q d t x ≤ level P a q f t x := by
  apply mul_le_mul_of_nonneg_left (add_le_add le_rfl h)
  unfold unit width; positivity

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem outer_test {d : ℝ → M → ℝ} (hp : 0 ≤ P) (hq : 0 < q) (ha : a < t)
    (ht : t < 0) (hc : 0 < c) (hn : decay P < (N:ℝ))
    (hl : 1 ≤ level P a q d t x) (hu : 0 < cut (level P a q d t x))
    (h : Raw F.S d 1 (P / min (width a q t) (clock t)) t x f)
    (hs : slopeSq (F.S.metric t) (f t) x = 1) :
    StrictTest F (bump N P a q c d) t x := by
  have he : level P a q f t x = level P a q d t x := by rw [level,level,h.eq]
  have hz := cut_lt hu
  have hv : 0 < 2-profile (level P a q d t x) := (lt_max_iff.mp hu).resolve_right (lt_irrefl _)
  have eq : 2 + -1*(1+(level P a q f t x-1)^4) = cut (level P a q d t x) := by
    rw [cut,max_eq_left hv.le,high hl,he]; ring
  obtain ⟨R,j,hr,hd⟩ := level_jet hp hq ha.le ht.le h hs (he.trans_le hz.le)
  obtain ⟨J,hg⟩ := shift (scale (quartic j) (-1)) (hasDerivAt_const t 2)
  refine strict_square hq ha hc eq (hu.trans_eq eq.symm) ?_ ?_ J ?_
  · exact h.spatial.mono fun _ hy => dominated (level_le hp hy)
  · exact h.past.mono fun _ hy => dominated (level_le hp hy)
  · rw [hg,slope_scale (quartic j).reg,quartic_slope j]
    exact cutoff_decay hp (by linarith only [he,hl]) (by linarith only [he,hz])
      (by rw [eq]; exact hu) (by ring) (span_pos hq ha.le) (weight_pos _ hc hq ha.le)
      hd hr hn

variable [NeZero (Module.finrank ℝ E)] [ConnectedSpace M]

theorem bump_test (hr : Nonneg F) (hk : Cap F K) (o : M)
    (hp : P = penalty (Module.finrank ℝ E) K) (hq : 0 < q) (ha : a < t)
    (ht : t < 0) (hc : 0 < c) (hn : decay P < (N:ℝ))
    (hu : 0 < cut (level P a q (radius F.S o) t x)) :
    StrictTest F (bump N P a q c (radius F.S o)) t x := by
  subst P
  have hp := penalty_nn (Module.finrank ℝ E) K
  rcases lt_or_ge (level (penalty (Module.finrank ℝ E) K) a q (radius F.S o) t x) 1 with h|h
  · exact inner_test F hp hq ha hc hn h (level_cont F o x hp hq ha.le ht)
  obtain ⟨_,j,hs⟩ := raw_distance hr hk o ht (width_pos hq ha.le) (outer hp hq ha.le ht.le h)
  exact outer_test hp hq ha ht hc hn h hu j hs

end ScalarSpread
end AncientKRF
end

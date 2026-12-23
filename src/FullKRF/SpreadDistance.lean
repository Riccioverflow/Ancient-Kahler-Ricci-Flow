import FullKRF.RealDetect

/-! # Distance jets at any positive comparison radius -/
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

variable [NeZero (Module.finrank ℝ E)]
theorem raw_distance (hrc : Nonneg F) (k : Cap F K) (o : M) (ht : t < 0)
    (hw : 0 < w) (hx : w ≤ radius F.S o t x) :
    ∃ φ, Raw F.S (radius F.S o) 1 (penalty (Module.finrank ℝ E) K / min w (clock t)) t x φ ∧
      slopeSq (F.S.metric t) (φ t) x = 1 := by
  have hd := clock_pos ht.le
  let u := min w (clock t)
  have hu' : 0 < u := lt_min hw hd
  have hu₁ : u ≤ clock t := min_le_right _ _
  have hr (y : M) (v : TangentSpace I y) :
      ricciTensor (F.S.metric t) y v v ≤ K^2/u^2 * (F.S.metric t).inner y v v :=
    ((hrc t ht.le y).diag v).trans
      (mul_le_mul_of_nonneg_right ((k t ht.le y).trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (pow_le_pow_left₀ hu'.le hu₁ _))) (metric_inner_self_nonneg _ _ _))
  obtain ⟨φ,he,hs,hd',hg,hg',hu,hl⟩ :=
    exists_distance_upper_support_of_ricci_le_on_ball F.S F.onPast
      (t := t) ht (F.complete t ht.le) o hu' (div_nonneg (sq_nonneg K) (sq_nonneg u))
      (fun y _ => hr y) x ((min_le_left _ _).trans hx)
  have hp : 0 < φ t x := by rw [he]; exact hw.trans_le hx
  have aux (s : ℝ) (y : M) (hpos : 0 < φ s y)
      (hup : riemannianEDistOf (F.S.metric s) o y ≤ ENNReal.ofReal (φ s y)) :
      radius F.S o s y ≤ φ s y :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hup).trans_eq (ENNReal.toReal_ofReal hpos.le)
  refine ⟨φ,⟨he,?_,?_,⟨⟨hg,hg'⟩,hd'.hasDerivAt,rfl⟩,?_,?_⟩,hu⟩
  · filter_upwards [hs,hg.self_of_nhds.continuousAt.eventually (lt_mem_nhds hp)]
      with y hy hy'
    exact aux t y hy' (hy t)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (hd'.continuousAt.eventually
      (lt_mem_nhds hp))] with s hh
    exact aux s x hh (hs.self_of_nhds s)
  · exact hu.le.trans_eq (by norm_num)
  · refine le_trans ?_ hl
    unfold penalty
    apply neg_le_neg
    change _ / u + K^2/u^2*u ≤ _ / u
    field_simp
    nlinarith [sq_nonneg DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound]

end ScalarSpread
end AncientKRF
end

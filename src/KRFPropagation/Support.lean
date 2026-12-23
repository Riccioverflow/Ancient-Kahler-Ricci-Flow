import KRFPropagation.Front
import KRFPropagation.Evolution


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
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Propagation
open Harnack Harnack.Height Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 1100000

variable [SigmaCompactSpace M] {F : AncientFlow I M} {K : ℝ}

/-- A time-independent upper bound for the cost of the Calabi support,
after multiplication by the square root of backward time. -/
def penalty (n : ℕ) (K : ℝ) :=
  2 * (n:ℝ) * DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound ^ 2 + K^2

theorem penalty_nn (n : ℕ) (K : ℝ) : 0 ≤ penalty n K := by unfold penalty; positivity

def Cap (F : AncientFlow I M) (K : ℝ) : Prop :=
  ∀ s ≤ 0, ∀ y, F.S.scalar s y ≤ K^2 / (clock s)^2

theorem cap_of_decay (h : F.IsTypeI) : ∃ K : ℝ, 0 < K ∧ Cap F K := by
  obtain ⟨C,hc,h⟩ := h
  let v := (Module.finrank ℝ E : ℝ)^2 * C
  have hn : 0 ≤ v := by unfold v; positivity
  refine ⟨v+1,by positivity,fun s hs y => (scalar_le_norm _ _).trans ?_⟩
  have u := mul_le_mul_of_nonneg_left (h s hs y) (sq_nonneg (Module.finrank ℝ E : ℝ))
  rw [← mul_div_assoc,abs_of_nonpos hs,←sub_eq_add_neg,←clock_sq hs] at u
  exact u.trans (div_le_div_of_nonneg_right (show v ≤ (v+1)^2 by nlinarith) (sq_nonneg _))

variable [NeZero (Module.finrank ℝ E)] [ConnectedSpace M]

omit [ConnectedSpace M] in
theorem distance (h : F.KappaSolution J κ) (k : Cap F K) (o : M) (ht : t < 0)
    (hx : clock t ≤ radius F.S o t x) :
    ∃ φ, Raw F.S (radius F.S o) 1 (penalty (Module.finrank ℝ E) K / clock t) t x φ := by
  have hd := clock_pos ht.le
  have hr (y : M) (v : TangentSpace I y) :
      ricciTensor (F.S.metric t) y v v ≤ K^2/(clock t)^2 * (F.S.metric t).inner y v v :=
    (Radial.ricci_diag (h.kahler t ht.le) y (h.bk t ht.le y) v).trans
      (mul_le_mul_of_nonneg_right (k t ht.le y) (metric_inner_self_nonneg _ _ _))
  obtain ⟨φ,he,hs,hd',hg,hg',hu,hl⟩ :=
    exists_distance_upper_support_of_ricci_le_on_ball F.S F.onPast
      (t := t) ht (F.complete t ht.le) o hd (div_nonneg (sq_nonneg K) (sq_nonneg (clock t)))
      (fun y _ => hr y) x hx
  have hp : 0 < φ t x := by rw [he]; exact hd.trans_le hx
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
    unfold penalty
    apply neg_le_neg
    field_simp
    nlinarith [sq_nonneg DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound]


end Propagation
end AncientKRF

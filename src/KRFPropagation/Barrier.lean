import KRFPropagation.Slab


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

variable [SigmaCompactSpace M] [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]
  {F : AncientFlow I M} {K a b L B : ℝ}
local notation "P" => penalty (Module.finrank ℝ E) K

theorem lower_exists (h : F.KappaSolution J κ) (k : Cap F K) (o : M)
    (ht : t < 0) (hb : clock t ≤ B) (hl : L*clock t ≤ B)
    (hw : 0 < front L B (radius F.S o) t x) :
    ∃ f, Lower F.S (front L B (radius F.S o)) L P t x f := by
  rcases lt_or_ge (radius F.S o t x) B with hx|hx
  · have c := radius_cont F o x ht
    have cy := c.comp (f := fun y => (t,y)) (continuous_const.prodMk continuous_id).continuousAt
    have cs := c.comp (f := fun s => (s,x)) (continuous_id.prodMk continuous_const).continuousAt
    exact near_support F.S L ht.le (penalty_nn _ _) ((clock_pos ht.le).trans_le hb) hx
      (cy.eventually (gt_mem_nhds hx)) (cs.continuousWithinAt.eventually (gt_mem_nhds hx))
  · obtain ⟨φ,hφ⟩ := distance h k o ht (hb.trans hx)
    exact far_support ht.le (penalty_nn _ _) hb hl hx hw hφ

theorem impossible (h : F.KappaSolution J κ) (k : Cap F K) (hk : 0 < K)
    (o : M) (ht : t < 0) (ha : a < t) (hb : clock t ≤ B) (hl : L*clock t ≤ B)
    (he : L = speed P K 2)
    (hf : score F.S.scalar (front L B (radius F.S o)) t x = 1)
    (hs : ∀ r ∈ Icc a t, ∀ y, score F.S.scalar (front L B (radius F.S o)) r y ≤ 1) :
    False := by
  subst L
  have hp := positive_of_cross hf.ge
  obtain ⟨f,hf'⟩ := lower_exists h k o ht hb hl hp
  rw [score,max_eq_left hp.le,←hf'.eq] at hf
  have hn := hf'.eq.symm ▸ hp
  obtain ⟨j,hd⟩ := scalar_heat h ht x
  have hc := contact hf'.jet j hd hn hf
    (hf'.spatial.mono fun y hy => score_le (hs t ⟨ha.le,le_rfl⟩ y) hy)
    (by
      filter_upwards [hf'.past,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds ha)] with s h1 h2 h3
      exact score_le (hs s ⟨le_of_lt h3,le_of_lt h2⟩ x) h1)
  exact contradiction hk (by norm_num) (clock_pos ht.le) hn hf (k t ht.le x)
    hf'.upper hf'.slope hc


end Propagation
end AncientKRF

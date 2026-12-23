import KRFPropagation.Barrier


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
  [T2Space (TangentBundle I M)] {F : AncientFlow I M} {K a b L B : ℝ}
local notation "P" => penalty (Module.finrank ℝ E) K

theorem propagate (h : F.KappaSolution J κ) (k : Cap F K) (hk : 0 < K)
    (o : M) (hb : b < 0) (_hab : a ≤ b)
    (he : L = speed P K 2) (eB : B = L*clock a)
    (hi : ∀ y, score F.S.scalar (front L B (radius F.S o)) a y < 1) :
    ∀ s ∈ Icc a b, ∀ y, score F.S.scalar (front L B (radius F.S o)) s y < 1 := by
  have hl : 1 ≤ L := he ▸ speed_ge (penalty_nn _ _) hk.le (by norm_num)
  have hu (s : ℝ) (hs : a ≤ s) : L*clock s ≤ B := by
    rw [eB]
    exact mul_le_mul_of_nonneg_left (clock_anti hs) (by linarith)
  have hc (s : ℝ) (hs : s ∈ Icc a b) : clock s ≤ B :=
    (le_mul_of_one_le_left (clock_pos (hs.2.trans hb.le)).le hl).trans (hu s hs.1)
  by_contra! fail
  obtain ⟨t,ht,x,hf,hs⟩ := first_level _
    (fun s hs y => score_cont F o y L B (hs.2.trans_lt hb)) hi
    ((F.complete b hb.le).closedEBall_isCompact o (4*B))
    (by
      intro s hs y hy
      have bound := outside ((clock_pos (hs.2.trans hb.le)).trans_le (hc s hs))
        (hu s hs.1) (positive_of_cross hy)
      have bb := (distance_mono h o y hs.2 hb.le).trans bound
      exact (ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ _ _)).symm.trans_le
        (ENNReal.ofReal_le_ofReal bb)) fail
  exact impossible h k hk o (ht.2.trans_lt hb) ht.1 (hc t ⟨ht.1.le,ht.2⟩)
    (hu t ht.1.le) he hf hs

theorem local_lower (h : F.KappaSolution J κ) (k : Cap F K) (hk : 0 < K)
    (o : M) (hb : b < 0) (hab : a ≤ b)
    (he : L = speed P K 2) (eB : B = L*clock a)
    (hx : radius F.S o b x ≤ B) (hr : 1 ≤ F.S.scalar b x * B^2) :
    ∃ y, radius F.S o a y ≤ 4*B ∧ 1 ≤ F.S.scalar a y * (2*B)^2 := by
  have hl : 1 ≤ L := he ▸ speed_ge (penalty_nn _ _) hk.le (by norm_num)
  have bp : 0 < B := eB.symm ▸ mul_pos (by linarith) (clock_pos (hab.trans hb.le))
  have he' : front L B (radius F.S o) b x = L*clock b+B := by
    rw [front,flat (show B⁻¹*radius F.S o b x ≤ 1 by
      rw [inv_mul_eq_div,div_le_iff₀ bp]; linarith)]
    ring
  have hn : 1 ≤ score F.S.scalar (front L B (radius F.S o)) b x := by
    apply hr.trans
    unfold score
    rw [he']
    have hv : B ≤ L*clock b+B := le_add_of_nonneg_left (mul_nonneg (by linarith) (clock_pos hb.le).le)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bp.le (hv.trans (le_max_left _ _)) 2)
      (h.curvature hb.le x).1
  by_contra! no
  refine hn.not_gt (propagate h k hk o hb hab he eB (fun y => ?_) b ⟨hab,le_rfl⟩ x)
  by_contra! g
  have hp := positive_of_cross g
  have hh := no y (outside bp eB.ge hp)
  apply hh.not_ge
  apply g.trans
  apply mul_le_mul_of_nonneg_left _ (h.curvature (hab.trans hb.le) y).1
  apply pow_le_pow_left₀ (le_max_right _ _) _ 2
  rw [max_eq_left hp.le,front,← eB]
  linarith only [mul_le_mul_of_nonneg_left (Harnack.Height.one_le
    (B⁻¹*radius F.S o a y)) bp.le]


end Propagation
end AncientKRF

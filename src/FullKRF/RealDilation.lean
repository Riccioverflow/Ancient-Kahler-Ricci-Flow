import FullKRF.PICLimit
import KRFDilation
import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNonnegative

/-! # Real Type-I dilations with an arbitrary sequence of marked points

Adapted from H03 KRFDilation.Compactness. The inputs are the real weak PIC₂
condition, Type-I decay and noncollapsing. No complex structure is chosen. -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits

universe u
namespace AncientKRF.RealBackward
set_option maxHeartbeats 1050000
variable {n : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {κ A : ℝ}

/-- The scales and marked points are prescribed, with one curvature
constant valid for all scales and all times s < 1. -/
structure Train (F : AncientFlow (𝓡 n) M) (κ : ℝ) where
  sol : Paper.RealKappa F κ
  decay : F.IsTypeI
  T : ℕ → ℝ
  pos : ∀ i, 0 < T i
  large : Tendsto T atTop atTop
  p : ℕ → M
  C : ℝ
  cp : 0 < C
  curvature : ∀ i, ∀ s < 1, ∀ x,
    rmNorm ((F.dilate (pos i)).metric s) x ≤ C / (1-s)

noncomputable def train (h : Paper.RealKappa F κ) (hi : F.IsTypeI)
    {T : ℕ → ℝ} (hp : ∀ i, 0 < T i) (ht : Tendsto T atTop atTop) (p : ℕ → M) :
    Train F κ :=
  let e := AncientFlow.dilate_typeI hi
  ⟨h,hi,T,hp,ht,p,e.choose,e.choose_spec.1,fun i => e.choose_spec.2 _ (hp i)⟩

def window (ha : 0 < A) :=
  RealTimeInterval.openInterval (-A) 1 0 ⟨neg_neg_of_pos ha,zero_lt_one⟩

namespace Train
variable (B : Train F κ)
def term (i : ℕ) := F.dilate (B.pos i)

theorem past (i : ℕ) {s : ℝ} (hs : s < 1) : B.T i * (s-1) ≤ 0 :=
  (mul_neg_of_pos_of_neg (B.pos i) (sub_neg.mpr hs)).le

theorem nc (i : ℕ) {s : ℝ} (hs : s < 1) : SliceNoncollapsed ((B.term i).metric s) κ := by
  rw [term,F.dilate_metric]
  exact (noncollapse_scale_iff _ _ _).mpr (B.sol.nc _ (B.past i hs))

theorem pic (i : ℕ) {s : ℝ} (hs : s < 1) (x : M) :
    Paper.PIC2 (paperRm ((B.term i).metric s) x) := by
  rw [term,F.dilate_metric]
  exact (B.sol.pic _ (B.past i hs) x).scale _

theorem scalar (i : ℕ) {s : ℝ} (hs : s < 1) (x : M) :
    (B.term i).scalar s x ∈ Icc 0 ((n:ℝ)^2 * (B.C / (1-s))) := by
  constructor
  · apply metricScalarAt_nonnegative_of_sectional_nonnegative
    intro y v w
    have hh := (B.pic i hs y).plane (Eternal.algebraic _ _) v w
    have alg := mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule ((B.term i).metric s) y)
    have he : metricRm04StandardAt ((B.term i).metric s) y v w w v =
        -metricRm04StandardAt ((B.term i).metric s) y v w v w :=
      (alg.pair_swap _ _ _ _).trans (alg.anti_first _ _ _ _)
    rw [he]
    exact hh
  have u := scalar_le_norm ((B.term i).metric s) x
  rw [finrank_euclideanSpace_fin] at u
  exact u.trans (mul_le_mul_of_nonneg_left (B.curvature i s hs x) (sq_nonneg _))

theorem complete_metric (i : ℕ) {s : ℝ} (hs : s < 1) :
    RiemannianMetricComplete ((B.term i).metric s) := by
  rw [term,F.dilate_metric]
  exact (F.complete _ (B.past i hs)).scaleMetric _ _

variable [T2Space (TangentBundle (𝓡 n) M)]
def pointed (ha : 0 < A) : PointedFlowSeq.{u} (I := 𝓡 n) where
  D := window ha
  term i := {
    M := M
    topology := inferInstance
    charted := inferInstance
    smooth := inferInstance
    sigmaCompact := inferInstance
    t2 := inferInstance
    t2TangentBundle := inferInstance
    basepoint := B.p i
    S := B.term i
    isSolution := F.dilate_solution (B.pos i) ha
  }

theorem complete (ha : 0 < A) : FlowMetricComplete (B.pointed ha) where
  complete_on i _ hs := (B.complete_metric i hs.2).complete

theorem bounded (ha : 0 < A) :
    FlowCurvatureBoundedOnCompactWindows (B.pointed ha) where
  bound_on_window a b sub := by
    by_cases hab : a ≤ b
    · have hb : b < 1 := (sub (right_mem_Icc.mpr hab)).2
      refine ⟨(B.C / (1-b))^2,sq_nonneg _,fun i s hs x => ?_⟩
      have h := (B.curvature i s (hs.2.trans_lt hb) x).trans
        (div_le_div_of_nonneg_left B.cp.le (sub_pos.mpr hb) (sub_le_sub_left hs.2 1))
      have e := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rw [Real.sq_sqrt (FiberMetric.normSq0S_nonneg ((F.dilate (B.pos i)).metric s) x 4 (metricRm04At _ _))] at e
      exact e
    · exact ⟨0,le_rfl,fun _ _ hs => (hab (hs.1.trans hs.2)).elim⟩

end Train
end AncientKRF.RealBackward
end

noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits

universe u
namespace AncientKRF.RealBackward
set_option maxHeartbeats 1200000
variable {n : ℕ} [NeZero n]
local instance posRank : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {κ A : ℝ}

namespace Train
variable (B : Train F κ)

/-- Uniform injectivity at manuscript time −1 for arbitrary moving marks. -/
theorem inj (ha : 0 < A) :
    Nonempty (FlowScaleInjectivityBound (B.pointed ha)) := by
  have hk := (B.nc 0 zero_lt_one).1
  let D : ℝ := (n:ℝ)^2 * B.C
  have hd : 0 ≤ D := mul_nonneg (sq_nonneg _) B.cp.le
  let r := (Real.sqrt (D+1))⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hD : D ≤ 1/r^2 := by
    rw [show r = (Real.sqrt (D+1))⁻¹ from rfl, inv_pow, one_div, inv_inv,
      Real.sq_sqrt (by positivity)]
    linarith
  obtain ⟨ρ,hρ,h⟩ := Bounds.exists_uniform_injectivityRadius_of_base_ball_volume.{u}
    n (NeZero.pos _) hr (show 0 < κ * r^n by positivity) zero_lt_one B.cp
  refine ⟨⟨ρ,hρ,?_⟩⟩
  intro i
  let X := (B.pointed ha).atZero.obj i
  have h0 : (0 : ℝ) ∈ (B.pointed ha).D.carrier := ⟨neg_neg_of_pos ha,zero_lt_one⟩
  apply h X ((B.complete ha).complete_on i 0 h0)
  · have hv := (B.nc i zero_lt_one).volume (B.p i) hr (fun x _ => by
      apply le_trans _ hD
      have hall := (B.scalar i zero_lt_one x).2
      rw [sub_zero,div_one] at hall
      exact hall)
    rw [finrank_euclideanSpace_fin] at hv
    exact hv
  · intro x _
    have e := B.curvature i 0 zero_lt_one x
    rw [sub_zero, div_one] at e
    exact e
  · change riemannianEDistOf ((B.term i).metric 0) (B.p i) (B.p i) < ENNReal.ofReal 1
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr zero_lt_one

/-- Hamilton compactness with no injectivity or convergence hypothesis.
The upper endpoint 1 is the singular time of the translated dilation. -/
theorem compact [ConnectedSpace M] (ha : 0 < A) :
    ∃ L : PointedFlowData.{u} (I := 𝓡 n) (B.pointed ha).D, ∃ σ : ℕ → ℕ,
      StrictMono σ ∧ Nonempty (SmoothCGHConverges (B.pointed ha) L σ) ∧
      ∀ s ∈ (B.pointed ha).D.carrier, MetricComplete (L.atTime s) := by
  obtain ⟨hi⟩ := B.inj ha
  exact compactnessSolution (show (0:ℝ) ∈ Ioo (-A) 1 from ⟨neg_neg_of_pos ha,zero_lt_one⟩)
    (B.pointed ha) rfl (B.complete ha) (B.bounded ha) hi (fun _ => ‹ConnectedSpace M›)

variable {B} {ha : 0 < A} {L : PointedFlowData.{u} (I := 𝓡 n) (B.pointed ha).D}
  {σ : ℕ → ℕ}

omit [NeZero n] in
theorem limit_at_mark (h : SmoothCGHConverges (B.pointed ha) L σ) :
    Tendsto (fun i => B.T (σ i) * F.S.scalar (-B.T (σ i)) (B.p (σ i))) atTop
      (𝓝 (Blowups.scalar L 0 L.basepoint)) := by
  have e := h.scalar_converges 0 (show (0:ℝ) ∈ Ioo (-A) 1 from ⟨neg_neg_of_pos ha,zero_lt_one⟩) L.basepoint
  refine e.congr' (Eventually.of_forall (fun i => ?_))
  let y : M := h.spatial.maps.map i L.basepoint
  have ey : y = B.p (σ i) := h.spatial.maps.basepoint_map i
  change (F.dilate (B.pos (σ i))).scalar 0 y = B.T (σ i) * F.S.scalar (-B.T (σ i)) (B.p (σ i))
  rw [ey]
  rw [F.dilate_scalar, zero_sub, mul_neg_one]

omit [NeZero n] in
theorem limit_bounds (h : SmoothCGHConverges (B.pointed ha) L σ) {s : ℝ}
    (hs : s ∈ Ioo (-A) 1) (x : L.M) :
    Blowups.scalar L s x ∈ Icc 0 ((n:ℝ)^2 * (B.C / (1-s))) := by
  apply isClosed_Icc.mem_of_tendsto (h.scalar_converges s hs x)
  exact Eventually.of_forall (fun i => B.scalar (σ i) hs.2 (h.spatial.maps.map i x))

end Train
end AncientKRF.RealBackward
end

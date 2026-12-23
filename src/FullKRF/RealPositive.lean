import FullKRF.RealFixed
import KRFPropagation.Selection
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarZeroPropagation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.FlowOfMetric

/-! # Positivity on every negative slice, adapting H03 KRFPropagation.{Positive,Uniform,Result}

Use only a closed slab strictly inside the limiting time interval.
In particular no regularity of the limit at time zero is needed.
-/

noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace RealBackward
open scoped Eternal
set_option maxHeartbeats 1450000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {κ A : ℝ}
  {B : Train F κ} (c : Seed B)


open DifferentialGeometry.RicciFlow

/-- One positive value of a backward limit forces positivity on its slice. -/
theorem positive_slice {s : ℝ} (hs : s < 0)
    {y : (space c).M} (hy : 0 < (limit c).scalar s y) (z : (space c).M) :
    0 < (limit c).scalar s z := by
  let D := RealTimeInterval.infiniteOpen 0 (-1) (by norm_num)
  let X := flowOfMetric D (space c) (limit c).metric (full c).solution
  have nn (r : ℝ) (hr : r < 0) (x : (space c).M) : 0 ≤ (limit c).scalar r x :=
    RealPropagation.RicNonneg.scalar (((full c).pic r hr x).ricci x)
  have hsub : Set.Icc (s-1) (s/2) ⊆ D.regular := by
    intro r hr
    show r < 0
    linarith only [hr.2, hs]
  by_contra! h
  have hz : (limit c).scalar s z = 0 := h.antisymm (nn s hs z)
  have vanish := scalar_slice_zero_of_nonnegative_slab X (full c).connected
    (show s-1 < s by linarith) (show s < s/2 by linarith only [hs]) hsub
    (fun r hr x => nn r (hsub hr) x) z hz
  exact hy.ne' (vanish y)

/-- A point with uniformly positive rescaled scalar remaining in a bounded
rescaled ball suffices. There is no assertion about the limit of its coordinates. -/
theorem positive_everywhere {δ : ℝ} (ha : 0 < A) (hd : 0 < δ) (h : Visible B A δ) :
    ∀ z : (space c).M, 0 < (limit c).scalar (-1) z := by
  obtain ⟨y,_,hy⟩ := positive_in_limit c ha hd h
  have hp : 0 < (limit c).scalar (-1) y := lt_of_lt_of_le (half_pos hd) hy
  exact positive_slice c (by norm_num : (-1:ℝ) < 0) hp

theorem positive_mark {δ : ℝ} (ha : 0 < A) (hd : 0 < δ) (h : Visible B A δ) :
    0 < (limit c).scalar (-1) (space c).basepoint :=
  positive_everywhere c ha hd h _

/-- Uniformly visible curvature precludes decay to zero of the marked scalars
along the entire sequence. The comparison maps and time extraction are those
of the supplied canonical seed. -/
theorem cannot_decay (d : Seed B) {δ : ℝ} (ha : 0 < A) (hd : 0 < δ) (h : Visible B A δ)
    (hu : Tendsto (fun i => B.T i * F.S.scalar (-B.T i) (B.p i)) atTop (𝓝 0)) :
    False := by
  have hz : (limit d).scalar (-1) (space d).basepoint = 0 :=
    tendsto_nhds_unique (full d).scalar (hu.comp (full d).mono.tendsto_atTop)
  exact (positive_mark d ha hd h).ne' hz

variable [ConnectedSpace M]

/-- A uniform ball estimate forces a bound at the center for an arbitrary
family of allowed marks. The contradiction uses the same fixed sequence
of marks at every stage of the convergence. -/
theorem lower_at_marks (h : Paper.RealKappa F κ) (hi : F.IsTypeI) (P : ℝ → M → Prop)
    {δ : ℝ} (ha : 0 < A) (hd : 0 < δ)
    (hv : ∀ᶠ T : ℝ in atTop, ∀ o, P T o →
        ∃ y, Harnack.Height.radius F.S o (-T) y < A*Real.sqrt T ∧ δ ≤ T*F.S.scalar (-T) y) :
    ∃ d > (0:ℝ), ∀ᶠ T : ℝ in atTop,
      ∀ o, P T o → d ≤ T * F.S.scalar (-T) o := by
  refine Backward.uniform_of_no_decay P (fun T o => T * F.S.scalar (-T) o) ?_ ?_
  · intro T hT o _
    exact mul_nonneg hT.le (h.pic.nonneg _ (neg_nonpos.mpr hT.le) o).scalar
  intro T p hp ht hm hz
  let B := train h hi hp ht p
  have vis : Visible B A δ := by
    filter_upwards [ht.eventually hv] with i hi
    obtain ⟨y,hy,hy'⟩ := hi (p i) (hm i)
    change ∃ z ∈ riemannianBallOf ((F.dilate (hp i)).metric 0) (p i) A,
      δ ≤ (F.dilate (hp i)).scalar 0 z
    refine ⟨y,Backward.change_radius (hp i) (p i) y hy,?_⟩
    rw [F.dilate_scalar,zero_sub,mul_neg_one]
    exact hy'
  obtain ⟨d⟩ := seed_exists B
  exact cannot_decay d ha hd vis hz

/-- The detectability estimate applies on an expanding region in a single
later metric. The resulting lower bound is uniform on that region. -/
theorem parabolic_lower (h : Paper.RealKappa F κ) (hi : F.IsTypeI)
    {a : ℝ} (ha : a ≤ 0) {x : M} (hx : metricRm04At (F.S.metric a) x ≠ 0) :
    ∃ b < 0, ∃ q : M, ∃ d > (0:ℝ), ∀ᶠ T : ℝ in atTop,
      ∀ o, (Harnack.Height.radius F.S o b q)^2 ≤ T → d ≤ T * F.S.scalar (-T) o := by
  obtain ⟨b,hb,q,s,hs,δ,hd,hv⟩ := visible h.pic hi ⟨a,ha,x,hx⟩
  exact ⟨b,hb,q,lower_at_marks h hi (fun T o => (Harnack.Height.radius F.S o b q)^2 ≤ T) hs hd hv⟩

/-- A single positive lower bound works for every prescribed fixed point.
The threshold in backward time may depend on the point. -/
theorem fixed_lower (h : Paper.RealKappa F κ) (hi : F.IsTypeI)
    {a : ℝ} (ha : a ≤ 0) {x : M} (hx : metricRm04At (F.S.metric a) x ≠ 0) :
    ∃ d > (0:ℝ), ∀ o : M, ∀ᶠ T : ℝ in atTop, d ≤ T * F.S.scalar (-T) o := by
  obtain ⟨b,_,q,d,hd,hv⟩ := parabolic_lower h hi ha hx
  refine ⟨d,hd,fun o => ?_⟩
  filter_upwards [hv,eventually_ge_atTop ((Harnack.Height.radius F.S o b q)^2)] with T ht hq
  exact ht o hq

/-- A single scale-invariant lower bound at the mark survives at every
negative time of the same limiting flow. -/
theorem all_times (p : M) (hp : ∀ i, B.p i = p)
    {a : ℝ} (ha : a ≤ 0) {x : M} (hx : metricRm04At (F.S.metric a) x ≠ 0) :
    ∃ d > (0:ℝ), ∀ s < (0:ℝ),
      d ≤ (-s)*(limit c).scalar s (space c).basepoint ∧
      ∀ z, 0 < (limit c).scalar s z := by
  obtain ⟨d,hd,hl⟩ := fixed_lower B.sol B.decay ha hx
  obtain ⟨U,hU⟩ := eventually_atTop.mp (hl p)
  refine ⟨d,hd,fun s hs => ?_⟩
  have hs' := neg_pos.mpr hs
  have hmark : d ≤ (-s)*(limit c).scalar s (space c).basepoint := by
    apply ge_of_tendsto ((scalar_converges c (s+1) (time_shift hs)
      (space c).basepoint).const_mul (-s))
    filter_upwards [(full c).scales.eventually (eventually_ge_atTop (U/(-s)))] with i hi
    rw [centered, hp, Train.term, F.dilate_scalar,add_sub_cancel_right]
    have he := hU (B.T (index c i)*(-s)) ((div_le_iff₀ hs').mp hi)
    rw [mul_neg,neg_neg] at he
    linarith only [he]
  have hy : 0 < (limit c).scalar s (space c).basepoint :=
    pos_of_mul_pos_right (hd.trans_le hmark) hs'.le
  exact ⟨hmark,positive_slice c hs hy⟩

end RealBackward
end AncientKRF
end

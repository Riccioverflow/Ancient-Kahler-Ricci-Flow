import KRFPropagation.Potential

/-! # Positivity on every negative slice of a fixed-center limit -/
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
namespace Backward
open scoped Eternal
set_option maxHeartbeats 1450000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  {B : Train F J κ} (c : Seed B)

variable [ConnectedSpace M]
/-- A single scale-invariant lower bound at the mark survives at every
negative time of the same limiting flow. -/
theorem all_times (p : M) (hp : ∀ i, B.p i = p)
    {a : ℝ} (ha : a ≤ 0) {x : M} (hx : metricRm04At (F.S.metric a) x ≠ 0) :
    ∃ d > (0:ℝ), ∀ s < (0:ℝ),
      d ≤ (-s)*(limit c).scalar s (space c).basepoint ∧
      ∀ z, 0 < (limit c).scalar s z := by
  obtain ⟨d,hd,hl⟩ := fixed_lower B.sol ha hx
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

end Backward
end AncientKRF
end

/-! # Compactness of sublevels and attainment of the minimum -/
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
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  {B : Train F J κ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle




open Set

theorem compact_levels (c : Seed B) (f : C((space c).M,ℝ)) {D : ℝ}
    (hg : ∀ x, (max 0 (radial c x-D))^2/4 ≤ f x) (a : ℝ) :
    IsCompact {x | f x ≤ a} := by
  let P := space c
  let : ConnectedSpace P.M := c.targetConn
  have hc : RiemannianMetricComplete P.metric := ⟨c.compactness.limit_complete⟩
  refine (hc.closedEBall_isCompact P.basepoint (D+Real.sqrt (4*a))).of_isClosed_subset
    (isClosed_le f.continuous continuous_const) ?_
  intro x hx
  have hle : (max 0 (radial c x-D))^2 ≤ 4*a := by
    linarith only [(hg x).trans (show f x ≤ a from hx)]
  have hh := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_sq (le_max_left _ _)] at hh
  have hr : radial c x ≤ D+Real.sqrt (4*a) := by linarith only [(le_max_right _ _).trans hh]
  exact (ENNReal.ofReal_toReal (riemannianEDistOf_ne_top P.metric P.basepoint x)).ge.trans
    (ENNReal.ofReal_le_ofReal hr)

theorem has_minimum (c : Seed B) (f : C((space c).M,ℝ)) {D : ℝ}
    (hg : ∀ x, (max 0 (radial c x-D))^2/4 ≤ f x) :
    ∃ x, ∀ y, f x ≤ f y := by
  let q := (space c).basepoint
  obtain ⟨x,hx,hm⟩ := (compact_levels c f hg (f q)).exists_isMinOn
    ⟨q,show f q ≤ f q from le_rfl⟩ f.continuous.continuousOn
  refine ⟨x,fun y => ?_⟩
  rcases le_total (f y) (f q) with hy | hy
  · exact hm hy
  · exact (show f x ≤ f q from hx).trans hy

end Backward
end AncientKRF
end

/-! # Fixed-center blow-down and its marked reduced measure -/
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
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  {B : Train F J κ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle


variable [ConnectedSpace M]


open Set

/-- Any positive scale sequence tending to infinity and any fixed pole.
On the selected subsequence the smooth convergence of the flow and local
uniform convergence of the reduced potentials use the same spatial maps.
The reference metric on the limit is the slice at time −1. -/
theorem prescribed (h : F.KappaSolution J κ)
    {a : ℝ} (ha : a ≤ 0) {z : M} (hz : metricRm04At (F.S.metric a) z ≠ 0)
    (p : M) {T : ℕ → ℝ} (ht : ∀ i, 0 < T i) (hu : Tendsto T atTop atTop) :
    ∃ c : Seed (train h ht hu (fun _ => p)), CompleteLimit c ∧
      (limit c).metric (-1) = (space c).metric ∧
      (∃ d > (0:ℝ), ∀ s < (0:ℝ), d ≤ (-s)*(limit c).scalar s (space c).basepoint ∧
        ∀ x, 0 < (limit c).scalar s x) ∧
      ∃ (ψ : ℕ → ℕ) (f : C((space c).M,ℝ)), StrictMono ψ ∧ StrictMono (index c ∘ ψ) ∧
        (∀ A : Set (space c).M, IsCompact A →
          TendstoUniformlyOn (fun i x =>
            redLength F.S 0 p (compare c (ψ i) x) (T (index c (ψ i)))) f atTop A) ∧
        normalizedShrinkerMass (space c).metric f = asymptoticReducedVolume F.S 0 p ∧
        0 < normalizedShrinkerMass (space c).metric f ∧
        normalizedShrinkerMass (space c).metric f ≤ 1 ∧
        (∀ b : ℝ, IsCompact {x | f x ≤ b}) ∧
        (∃ x, ∀ y, f x ≤ f y) ∧
        ∃ η > (0:ℝ), ∃ K > (0:ℝ), ∃ D > (0:ℝ), ∀ x,
          max η ((max 0 (radial c x-D))^2/4) ≤ f x ∧ f x ≤ K^2 + (radial c x)^2/4 := by
  obtain ⟨c,hc⟩ := blowdown h ht hu (fun _ => p)
  obtain ⟨ψ,f,hψ,hf,hm,hpos,hupper,hbounds⟩ := potential c p (fun _ => rfl) ha hz
  refine ⟨c,hc,?_,all_times c p (fun _ => rfl) ha hz,ψ,f,hψ,hc.mono.comp hψ,hf,
    hm,hpos,hupper,?_,?_,hbounds⟩
  · change metric c (-1+1) = _
    rw [neg_add_cancel,initial]
  · obtain ⟨_,_,_,_,D,_,hg⟩ := hbounds
    exact compact_levels c f (D := D) (fun x => (le_max_right _ _).trans (hg x).1)
  · obtain ⟨_,_,_,_,D,_,hg⟩ := hbounds
    exact has_minimum c f (D := D) (fun x => (le_max_right _ _).trans (hg x).1)

end Backward
end AncientKRF
end

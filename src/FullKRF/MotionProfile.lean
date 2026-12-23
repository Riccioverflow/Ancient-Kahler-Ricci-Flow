import FullKRF.MotionSmooth
import FullKRF.MotionCut

/-! # Smoothness of a short-range function of the squared distance -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Conjugacy
set_option maxHeartbeats 850000

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Motion
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped ContDiff Manifold ENNReal
open _root_.Metric
variable {X : Type*} [MetricSpace X]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [ChartedSpace H X] [IsManifold I ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace I x)]
  [IsRiemannianManifold I X]
  [IsContinuousRiemannianBundle E (fun x : X => TangentSpace I x)]



open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
variable [FiniteDimensional ℝ E] [CompactSpace X]
  (g : SmoothRiemannianMetric I X) (hE : IsMetricNorm g)

include hE


omit [IsContinuousRiemannianBundle E (fun x : X => TangentSpace I x)] in
theorem regular_radius : ∃ R : ℝ, 0 < R ∧ ∀ p : X × X, dist p.1 p.2 ≤ R →
    ContMDiffAt (I.prod I) 𝓘(ℝ,ℝ) ∞ (fun q : X × X => dist q.1 q.2 ^ 2) p := by
  apply sublevel _ (continuous_fst.dist continuous_snd) (fun _ => dist_nonneg)
  rintro ⟨x,y⟩ h
  have he : x = y := dist_eq_zero.mp h
  subst y
  obtain ⟨U,hU,hx,hu⟩ :=
    Comparison.Distance.exists_open_contMDiff_riemannianEDistOf_sq g x
  have hd (z w : X) : (riemannianEDistOf g z w).toReal = dist z w := by
    rw [riemannianEDistOf_eq_riemannianEDist g hE,← IsRiemannianManifold.out (I := I),
      edist_dist,ENNReal.toReal_ofReal dist_nonneg]
  simp only [hd] at hu
  filter_upwards [(hU.prod hU).mem_nhds (show (x,x) ∈ U ×ˢ U from ⟨hx,hx⟩)] with p hp
  exact hu.contMDiffAt ((hU.prod hU).mem_nhds hp)

omit hE [IsManifold I ∞ X] [CompactSpace X] [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : X => TangentSpace I x)] [IsRiemannianManifold I X]
  [IsContinuousRiemannianBundle E (fun x : X => TangentSpace I x)] in
theorem smooth_profile {r R : ℝ} (hr : 0 < r) (h : 2*r ≤ R)
    (hd : ∀ p : X × X, dist p.1 p.2 ≤ R →
    ContMDiffAt (I.prod I) 𝓘(ℝ,ℝ) ∞ (fun q : X × X => dist q.1 q.2 ^ 2) p) :
    ContMDiff (I.prod I) 𝓘(ℝ,ℝ) ∞ (fun p : X × X => profile r (dist p.1 p.2 ^ 2)) := by
  intro p
  rcases le_or_gt (dist p.1 p.2) R with h₀|h₀
  · exact (contMDiff_iff_contDiff.mpr (profile_smooth r)).contMDiffAt.comp p (hd p h₀)
  apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.dist continuous_snd).continuousAt.eventually
    (lt_mem_nhds h₀)] with q hq
  apply profile_high hr
  have he : 2*r ≤ dist q.1 q.2 := h.trans (le_of_lt hq)
  nlinarith [sq_nonneg r]

end Motion

end Conjugacy

end Paper
end AncientKRF
end

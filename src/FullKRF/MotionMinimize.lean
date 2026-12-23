import FullKRF.MotionTube

/-! # Uniform minimizing radius on compact subsets of a complete Riemannian manifold -/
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
variable [FiniteDimensional ℝ E] [SigmaCompactSpace X] [CompleteSpace X]
  (g : SmoothRiemannianMetric I X) (hE : IsMetricNorm g)

include hE


variable [NeZero (Module.finrank ℝ E)]

theorem minimizing_vector (x y : X) :
    ∃ v : TangentSpace I x, expMapIntrinsic g hE x v = y ∧
      Real.sqrt (g.inner x v v) = dist x y := by
  have ht : riemannianEDist I x y ≠ ⊤ := by
    rw [← IsRiemannianManifold.out (I := I)]
    exact edist_ne_top _ _
  obtain ⟨v,hv,he⟩ := Exponential.minExp_of_ne_top g hE x y ht
  rw [← IsRiemannianManifold.out (I := I),edist_dist,ENNReal.toReal_ofReal dist_nonneg] at he
  exact ⟨v,hv,he⟩

theorem minimizing_on_compact {K : Set X} (hK : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ K, ∀ v : TangentSpace I x, Real.sqrt (g.inner x v v) ≤ R →
      dist x (expMapIntrinsic g hE x v) = Real.sqrt (g.inner x v v) := by
  let P := fun R : ℝ => fun x : X => ∀ v : TangentSpace I x, Real.sqrt (g.inner x v v) ≤ R →
    dist x (expMapIntrinsic g hE x v) = Real.sqrt (g.inner x v v)
  have hs : ∀ᶠ R in 𝓝 (0:ℝ), ∀ x ∈ K, P R x := by
    apply hK.eventually_forall_of_forall_eventually
    intro x _
    let B := Exponential.DiagonalExponential.standardDiagonalInverseBranch g hE x
    obtain ⟨r,hr,ht⟩ := branch_tube g hE x B
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hr),
      continuousAt_snd.eventually ht] with q hq hy
    intro v hv
    let z := expMapIntrinsic g hE q.2 v
    obtain ⟨w,hw,he⟩ := minimizing_vector g hE q.2 z
    have hu : dist q.2 z ≤ Real.sqrt (g.inner q.2 v v) := by
      have h₀ := Geodesic.dist_intrinsicGeodesic_le_mul g hE q.2 v zero_le_one
      rwa [intrinsicGeodesic_zero,sub_zero,mul_one] at h₀
    have hi := hy v (hv.trans_lt hq)
    have hj := hy w (he.trans_lt ((hu.trans hv).trans_lt hq))
    have hm : B.hom ⟨q.2,w⟩ = B.hom ⟨q.2,v⟩ :=
      (B.hom_eq hj).trans ((congrArg (Prod.mk q.2) hw).trans (B.hom_eq hi).symm)
    have hh : w = v := by
      have hb := B.hom.injOn hj hi hm
      exact (TotalSpace.mk_inj.mp hb)
    rw [hh] at he
    exact he.symm
  have hp : ∀ᶠ R in 𝓝[>] (0:ℝ), 0 < R := self_mem_nhdsWithin
  obtain ⟨r,hr,h⟩ := (hp.and (hs.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨r,hr,h⟩

theorem uniform_minimizing [CompactSpace X] :
    ∃ R : ℝ, 0 < R ∧ ∀ x : X, ∀ v : TangentSpace I x, Real.sqrt (g.inner x v v) ≤ R →
      dist x (expMapIntrinsic g hE x v) = Real.sqrt (g.inner x v v) := by
  obtain ⟨r,hr,h⟩ := minimizing_on_compact g hE (isCompact_univ (X := X))
  exact ⟨r,hr,fun x => h x (mem_univ _)⟩

end Motion

end Conjugacy

end Paper
end AncientKRF
end

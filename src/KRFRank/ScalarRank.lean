import KRFRank.ScalarRigidity

/-! # An intrinsic scalar criterion in real Ricci rank at most four -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply


open TwoPlanes Backward

open Symmetry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

omit [ConnectedSpace M] in
theorem Product.Models.scalar_iff_factor {k d : ℕ} {B : RicciFactor.{u} d κ}
    (h : Product.Models B k F J) {t : ℝ} (ht : t ≤ 0) :
    (∀ x y, F.S.scalar t x = F.S.scalar t y) ↔
      (∀ x y, B.flow.S.scalar t x = B.flow.S.scalar t y) := by
  obtain ⟨e,_,he⟩ := h
  have hw (p : B.N × CSpace k) : F.S.scalar t (e p) = B.flow.S.scalar t p.1 := by
    change metricScalarAt (F.S.metric t) (e p) = _
    rw [← metricScalar_cross _ e,he _ ht,metricScalarAt_productMetric,
      euclideanMetric_scalarCurvature,add_zero]
    rfl
  constructor
  · intro hh x y
    exact (hw (x,0)).symm.trans ((hh _ _).trans (hw (y,0)))
  intro hh x y
  obtain ⟨p,rfl⟩ := e.surjective x
  obtain ⟨q,rfl⟩ := e.surjective y
  exact (hw p).trans ((hh p.1 q.1).trans (hw q).symm)

omit [ConnectedSpace M] in
theorem Classification.scalar_constant (h : Classification F J)
    {t : ℝ} (ht : t ≤ 0) (x y : M) : F.S.scalar t x = F.S.scalar t y := by
  rcases h with hf | ⟨_,_,_,_,_,_,_,hs,hm⟩
  · obtain ⟨m,_,e,_,_,he⟩ := hf x
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    change metricScalarAt (F.S.metric t) (e a) = metricScalarAt (F.S.metric t) (e b)
    rw [← metricScalar_cross _ e a,← metricScalar_cross _ e b,
      he t ht,euclideanMetric_scalarCurvature,euclideanMetric_scalarCurvature]
  exact (hm.scalar_iff_factor ht).mpr (symmetric_scalar_constant hs t ht) x y

theorem AncientFlow.KappaSolution.parallel_of_scalar_rank_lt_six
    (h : F.KappaSolution J κ) {s : ℝ} (hs : s ≤ 0) {p : M}
    (hr : ricciRank (F.S.metric s) p < 6)
    {t : ℝ} (ht : t < 0) (hz : ∀ x y, F.S.scalar t x = F.S.scalar t y) :
    ParallelCurvature (F.S.metric t) := by
  rcases h.classification_or_factor with hh|⟨d,_,_,_,_,⟨i,hi⟩,hd,_,he,_⟩
  · exact hh.parallel ht.le
  have h₁ := he s hs p
  obtain ⟨_,k,B,_,_,hm⟩ := h.rank_four_compact hs
    (show ricciRank (F.S.metric s) p = 4 by omega)
  apply (hm.parallel_iff_factor ht.le).mpr
  apply B.solution.parallel_of_scalar_four rfl ht
  have hv := (hm.scalar_iff_factor ht.le).mp hz
  let x : B.N := Classical.arbitrary B.N
  have hx : B.flow.S.scalar t = fun _ => B.flow.S.scalar t x := funext (fun y => hv y x)
  intro y
  rw [hx,gradientFun_const]

theorem AncientFlow.KappaSolution.classification_iff_scalar_rank_lt_six
    (h : F.KappaSolution J κ) {s : ℝ} (hs : s ≤ 0) {p : M}
    (hr : ricciRank (F.S.metric s) p < 6) :
    Classification F J ↔ ∀ t ≤ (0:ℝ), ∃ a ≤ t, ∀ x y, F.S.scalar a x = F.S.scalar a y := by
  refine ⟨fun hc t ht => ⟨t,le_rfl,hc.scalar_constant ht⟩,fun hR => ?_⟩
  apply h.classification_iff_parallel_past.mpr
  intro t ht
  obtain ⟨a,ha,hc⟩ := hR (t-1) (by linarith)
  exact ⟨a,by linarith,h.parallel_of_scalar_rank_lt_six hs hr (by linarith) hc⟩

end AncientKRF
end

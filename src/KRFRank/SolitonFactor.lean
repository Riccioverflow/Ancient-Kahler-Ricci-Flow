import KRFRank.Cover
import KRFRank.Descent
import KRFSphere.Lift
import KRFRank.LeftSoliton

/-! # The positive Ricci factor of a κ-solution with a shrinking terminal slice -/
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

open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

variable {d k : ℕ} {c : ℝ}

theorem Product.RicciFactor.curved_at_zero (B : RicciFactor.{u} d c) (hd : 0 < d)
    {f : C^∞⟮𝓡 d, B.N; ℝ⟯} (hs : gradientRicciSoliton (B.flow.S.metric 0) f 1) :
    Sphere.Curved (B.flow.S.metric 0) B.complex := by
  have hk := B.solution.kahler 0 le_rfl
  have hb := B.solution.bk 0 le_rfl
  obtain ⟨a,ha⟩ := gradientRicciSoliton_exists_normalized (B.flow.complete 0 le_rfl) hs zero_lt_one
  rw [scaleMetric_one_eq] at ha
  obtain ⟨C,_,hC⟩ := B.solution.bounded
  refine ⟨hk,hb,⟨_,ha⟩,⟨(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)^2 * C,?_⟩,?_⟩
  · intro x
    exact (scalar_le_norm _ x).trans (mul_le_mul_of_nonneg_left (hC 0 le_rfl x) (sq_nonneg _))
  obtain ⟨x⟩ := (inferInstance : Nonempty B.N)
  let : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; exact hd)
  obtain ⟨v,hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin d))
  refine ⟨x,lt_of_le_of_ne (pointwise_pinching hk x (hb x)).1 ?_⟩
  intro he
  have hr := hk.ricci_trace x v
  have hz := (scalar_zero_iff_flat hk x (hb x)).mp he.symm
  have h0 (w : TangentSpace (𝓡 d) x) :
      bisec (paperRm (B.flow.S.metric 0) x) (B.complex x) v w = 0 := by
    rw [bisec,paperRm,metricRm04StandardAt_apply,hz]
    exact neg_zero
  rw [Finset.sum_eq_zero (fun _ _ => h0 _)] at hr
  linarith only [hr,B.positive 0 le_rfl x v hv]

omit [ConnectedSpace M] in
/-- Restrict the potential upstairs at the Euclidean origin. -/
theorem Product.Models.left_soliton {B : RicciFactor.{u} d c}
    (m : Models B k F J) {f : C^∞⟮𝓡 n,M; ℝ⟯} (hs : gradientRicciSoliton (F.S.metric 0) f 1) :
    ∃ u : C^∞⟮𝓡 d,B.N; ℝ⟯, gradientRicciSoliton (B.flow.S.metric 0) u 1 := by
  obtain ⟨e,_,he⟩ := m
  obtain ⟨u,_,hu⟩ := Factor.left_shrinker hs e (he 0 le_rfl) 0
  exact ⟨u,hu⟩

end AncientKRF
end

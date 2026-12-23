import KRFRank.Positive
import KRFSurface.Result

/-! # Positive Ricci precludes the Euclidean alternative in positive dimension -/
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

theorem Product.RicciFactor.nonflat {d : ℕ} (B : RicciFactor.{u} d κ) (hd : 0 < d) (p : B.N) :
    ¬ ComplexEuclidean B.flow B.complex p := by
  rintro ⟨m,hm,e,_,_,hg⟩
  rw [finrank_euclideanSpace_fin] at hm
  have hn : 0 < Module.finrank ℂ (CSpace m) := by
    rw [finrank_euclideanSpace_fin]
    omega
  let : Nontrivial (CSpace m) := Module.finrank_pos_iff.mp hn
  obtain ⟨v,hv⟩ := exists_ne (0 : CSpace m)
  have hr := ricciTensor_pullbackCross (B.flow.S.metric 0) e 0 v v
  rw [hg 0 le_rfl,euclideanMetric_ricciTensor] at hr
  apply (B.positive 0 le_rfl (e 0) (mfderiv 𝓘(ℝ,CSpace m) (𝓡 d) e 0 v) ?_).ne hr
  intro he
  exact hv ((e.mfderivToContinuousLinearEquiv (by decide) 0).injective (he.trans (map_zero _).symm))

theorem Product.RicciFactor.surface {d : ℕ} (B : RicciFactor.{u} d κ) (hd : d = 2) :
    CompactHermitianSymmetric B.flow B.complex ∧ Cover.NonnegativeOperator (B.flow.S.metric 0) := by
  rcases Surface.theorem_3_3 B.solution hd with hf | ⟨hc,_,ho,_⟩
  · obtain ⟨p⟩ := (inferInstance : Nonempty B.N)
    exact (B.nonflat (by omega) p (hf p)).elim
  · exact ⟨hc,ho⟩

end AncientKRF
end

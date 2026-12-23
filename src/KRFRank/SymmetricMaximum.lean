import KRFRank.ImmersionObstruction
import KRFRank.RoundGeodesic
import KRFRank.HolUpperRigid
import KRFRank.NablaCriterion

/-! # A maximal positive holomorphic line on each positive symmetric factor -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable [ConnectedSpace M]


open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

open KahlerIdentities

theorem Product.RicciFactor.round_maximum {d : ℕ} [NeZero d] (B : RicciFactor.{u} d κ)
    (h : CompactHermitianSymmetric B.flow B.complex) :
    ∃ k, RoundMaximum (B.flow.S.metric 0) B.complex k ∧
      ∃ (p : B.N) (v : TangentSpace (𝓡 d) p), MaxLine (B.flow.S.metric 0) B.complex v (k^2) := by
  let : CompactSpace B.N := h.1
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hk := B.solution.kahler
  have hb (y) := (complexBK_iff ((hk 0 le_rfl).identities y)).mp (B.solution.bk 0 le_rfl y)
  obtain ⟨p,v,hv,hm⟩ := hol_max_general hk (t := 0) le_rfl
  let c := bisec (paperRm (B.flow.S.metric 0) p) (B.complex p) v v
  have hl : MaxLine (B.flow.S.metric 0) B.complex v c :=
    ⟨hk 0 le_rfl,hb p,hv,rfl,hm p⟩
  have hn : v ≠ 0 := by rintro rfl; simp at hv
  have hc : 0 < c := hl.positive_ricci (B.positive 0 le_rfl p v hn)
  refine ⟨Real.sqrt c,⟨hk 0 le_rfl,Symmetry.nabla_zero h 0 le_rfl,hb,
    Real.sqrt_pos.mpr hc,?_⟩,p,v,?_⟩
  · rw [Real.sq_sqrt hc.le]
    exact hm
  rwa [Real.sq_sqrt hc.le]

end AncientKRF
end

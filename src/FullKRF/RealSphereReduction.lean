import FullKRF.ForwardRound
import FullKRF.RealBoundaryReduction

/-! # A symmetric metric with a complex null plane on a sphere is the remaining obstruction -/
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
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

local instance sphereRank (k : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k+1))) = k+1) :=
  ⟨finrank_euclideanSpace_fin⟩

theorem RealLeaf.Obstruction.sphere {P : RealLeaf.{u} n} (h : P.Obstruction) :
    Nonempty (P.X ≃ₘ⟮𝓡 n,𝓡 n⟯ UnitSphere n) := by
  let : CompactSpace P.X := h.compact
  obtain ⟨κ,hn⟩ := h.nc
  have hd := h.dim
  exact Forward.sphere (realKappa_of_typeI P.pic P.typeI hn) (h.strict (by norm_num)) (by omega)

theorem RealLeaf.Obstruction.spherical_boundary {P : RealLeaf.{u} n} (h : P.Obstruction) :
    ∃ N : RealFactor.{u} n, N.Boundary ∧ Nonempty (N.X ≃ₘ⟮𝓡 n,𝓡 n⟯ UnitSphere n) := by
  obtain ⟨N,hn,⟨e⟩⟩ := h.boundary
  obtain ⟨d⟩ := h.sphere
  exact ⟨N,hn,⟨e.trans d⟩⟩

theorem RealKappa.spherical_reduction [ConnectedSpace M] (h : RealKappa F κ) (hi : F.IsTypeI)
    (hf : ¬ Nonempty (RealFlowCover F)) :
    ∃ d, 4 ≤ d ∧ d ≤ n ∧ (d = n → CompactSpace M) ∧
      ∃ N : RealFactor.{u} d, N.Boundary ∧ Nonempty (N.X ≃ₘ⟮𝓡 d,𝓡 d⟯ UnitSphere d) := by
  obtain ⟨d,hd,hc,P,hP⟩ := h.reduction hi hf
  exact ⟨d,hP.dim,hd,hc,hP.spherical_boundary⟩

end Paper
end AncientKRF
end

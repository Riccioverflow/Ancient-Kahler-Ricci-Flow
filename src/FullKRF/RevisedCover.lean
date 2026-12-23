import FullKRF.Paper11
import DifferentialGeometry.Topology.Covering.SimplyConnected
import DifferentialGeometry.Topology.Covering.DeckGroup

/-! # The trivial deck group asserted on the revision cover sheet -/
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

variable [ConnectedSpace M]

/-- No bound on the curvature is required to conclude simple connectivity. -/
theorem KahlerData.simply_connected (h : KahlerData F J κ) : SimplyConnectedSpace M :=
  h.solution.theorem_3_3_product.1

/-- The covering need not be presented as a product in advance. -/
theorem KahlerData.trivial_deck (h : KahlerData F J κ)
    {Y : Type*} [TopologicalSpace Y] [ConnectedSpace Y] {p : Y → M}
    (hp : IsCoveringMap p) :
    Function.Bijective p ∧ ∀ a : coveringDeckGroup p, a = 1 := by
  let : SimplyConnectedSpace M := h.simply_connected
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) _
  refine ⟨hp.bijective_sc,?_⟩
  intro a
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  exact coveringDeckGroup_eq_one_of_apply_eq hp a y
    (hp.bijective_sc.1 (coveringDeckGroup_map a y))

end Paper
end AncientKRF
end

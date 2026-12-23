import FullKRF.AncientOperator
import FullKRF.ThreeCompact
import FullKRF.Isotropic
import FullKRF.Paper11

/-! # The low-dimensional cases of Corollaries 2.16 and 3.17 -/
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

open Factor Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable [ConnectedSpace M]

theorem classification_le_three (hi : F.IsTypeI) (hc : F.Noncollapsed κ) (hd : n ≤ 3) :
    Nonempty (RealFlowCover F) :=
  theorem_1_2_le_three (weakPIC2_le_three F hd) hi hc hd

theorem corollary_2_16_le_three (_hp : WeakPIC1 F) (hi : F.IsTypeI) (hc : F.Noncollapsed κ)
    (hd : n ≤ 3) : Nonempty (RealFlowCover F) := classification_le_three hi hc hd

/-- In complex dimension one even the orthogonal sign condition is unnecessary. -/
theorem kahler_low (hj : F.Kahler J) (hc : F.Noncollapsed κ) (hd : n ≤ 3) :
    SimplyConnectedSpace M ∧ ∃ m k : ℕ, n = 2*m ∧ k ≤ m ∧
      ∃ B : RicciFactor.{u} (2*k) (κ / 4^(m-k)),
        CompactHermitianSymmetric B.flow B.complex ∧ Product.Models B (m-k) F J :=
  (show KahlerData F J κ from ⟨hj,(weakPIC2_le_three F hd).bk J,hc⟩).solution.theorem_3_3_product

theorem corollary_3_17_low (hj : F.Kahler J) (hc : F.Noncollapsed κ)
    (_h : OrthogonalBK F J ∨ WeakPIC F) (hd : n ≤ 3) :
    ∃ m k : ℕ, n = 2*m ∧ k ≤ m ∧
      ∃ B : RicciFactor.{u} (2*k) (κ / 4^(m-k)),
        CompactHermitianSymmetric B.flow B.complex ∧ Product.Models B (m-k) F J :=
  (kahler_low hj hc hd).2

end Paper
end AncientKRF
end

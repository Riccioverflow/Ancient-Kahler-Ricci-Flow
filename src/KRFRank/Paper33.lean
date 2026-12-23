import KRFRank.Theorem33

/-! # Theorem 3.3 with the expanded hypotheses of Lemma 3.2 -/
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

/-- Revised Theorem 3.3 with precisely the input data of H03's Lemma 3.2.
Here n is the real dimension, m and k are the complex dimensions of the
source and compact factor. The same biholomorphic isometry works for all t ≤ 0. -/
theorem theorem_3_3 (F : AncientFlow (𝓡 n) M) (J : TangentJ (𝓡 n) M)
    (kahler : ∀ t ≤ 0, IsKahler (F.S.metric t) J)
    (bk : ∀ t ≤ 0, ∀ x, ComplexBK (paperRm (F.S.metric t) x) (J x))
    (bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≤ 0, ∀ x, rmNorm (F.S.metric t) x ≤ B)
    (hκ : 0 < κ)
    (nc : ∀ t ≤ 0, ∀ p : M, ∀ r : ℝ, 0 < r →
      (∀ y ∈ riemannianBallOf (F.S.metric t) p r, F.S.scalar t y ≤ 1 / r^2) →
      ENNReal.ofReal κ * (ENNReal.ofReal r) ^ n ≤
        riemannianVolumeMeasure (𝓡 n) M (F.S.metric t) (riemannianBallOf (F.S.metric t) p r)) :
    ∃ m k : ℕ, n = 2*m ∧ k ≤ m ∧
      ∃ B : RicciFactor.{u} (2*k) (κ / 4^(m-k)),
        CompactHermitianSymmetric B.flow B.complex ∧ Product.Models B (m-k) F J := by
  have h : F.KappaSolution J κ := by
    refine ⟨kahler,bk,bounded,fun t ht => ⟨hκ,fun p r hr test => ?_⟩⟩
    rw [finrank_euclideanSpace_fin]
    exact nc t ht p r hr test
  exact h.theorem_3_3_product.2

end AncientKRF
end

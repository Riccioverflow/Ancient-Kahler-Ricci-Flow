import FullKRF.Uniform

/-! # Revised Proposition 3.16 and Theorem 1.1 -/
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

omit [ConnectedSpace M] in
theorem Paper.kahler_data (F : AncientFlow (𝓡 n) M) (J : TangentJ (𝓡 n) M)
    (kahler : ∀ t ≤ 0, IsKahler (F.S.metric t) J)
    (bk : ∀ t ≤ 0, ∀ x, ComplexBK (paperRm (F.S.metric t) x) (J x))
    (hκ : 0 < κ)
    (nc : ∀ t ≤ 0, ∀ p : M, ∀ r : ℝ, 0 < r →
      (∀ y ∈ riemannianBallOf (F.S.metric t) p r, F.S.scalar t y ≤ 1 / r^2) →
      ENNReal.ofReal κ * (ENNReal.ofReal r) ^ n ≤
        riemannianVolumeMeasure (𝓡 n) M (F.S.metric t) (riemannianBallOf (F.S.metric t) p r)) :
    Paper.KahlerData F J κ := by
  refine ⟨kahler,bk,fun t ht => ⟨hκ,fun p r hr test => ?_⟩⟩
  rw [finrank_euclideanSpace_fin]
  exact nc t ht p r hr test

/-- The noncompact statement of Proposition 3.16. The proof establishes
the same estimate on compact manifolds as well. -/
theorem proposition_3_16 (F : AncientFlow (𝓡 n) M) (J : TangentJ (𝓡 n) M)
    (_noncompact : ¬ CompactSpace M)
    (kahler : ∀ t ≤ 0, IsKahler (F.S.metric t) J)
    (bk : ∀ t ≤ 0, ∀ x, ComplexBK (paperRm (F.S.metric t) x) (J x))
    (hκ : 0 < κ)
    (nc : ∀ t ≤ 0, ∀ p : M, ∀ r : ℝ, 0 < r →
      (∀ y ∈ riemannianBallOf (F.S.metric t) p r, F.S.scalar t y ≤ 1 / r^2) →
      ENNReal.ofReal κ * (ENNReal.ofReal r) ^ n ≤
        riemannianVolumeMeasure (𝓡 n) M (F.S.metric t) (riemannianBallOf (F.S.metric t) p r)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≤ 0, ∀ x, rmNorm (F.S.metric t) x ≤ B :=
  (Paper.kahler_data F J kahler bk hκ nc).uniform

/-- The compact branch of Theorem 1.1, with the original flow as compact factor. -/
theorem theorem_1_1_compact [CompactSpace M] (F : AncientFlow (𝓡 n) M) (J : TangentJ (𝓡 n) M)
    (kahler : ∀ t ≤ 0, IsKahler (F.S.metric t) J)
    (bk : ∀ t ≤ 0, ∀ x, ComplexBK (paperRm (F.S.metric t) x) (J x))
    (hκ : 0 < κ)
    (nc : ∀ t ≤ 0, ∀ p : M, ∀ r : ℝ, 0 < r →
      (∀ y ∈ riemannianBallOf (F.S.metric t) p r, F.S.scalar t y ≤ 1 / r^2) →
      ENNReal.ofReal κ * (ENNReal.ofReal r) ^ n ≤
        riemannianVolumeMeasure (𝓡 n) M (F.S.metric t) (riemannianBallOf (F.S.metric t) p r)) :
    CompactHermitianSymmetric F J :=
  (Paper.kahler_data F J kahler bk hκ nc).solution.theorem_3_3_compact

/-- Theorem 1.1 on the original connected manifold. The isometry is
biholomorphic and time independent. The Euclidean factor may have dimension zero. -/
theorem theorem_1_1 (F : AncientFlow (𝓡 n) M) (J : TangentJ (𝓡 n) M)
    (kahler : ∀ t ≤ 0, IsKahler (F.S.metric t) J)
    (bk : ∀ t ≤ 0, ∀ x, ComplexBK (paperRm (F.S.metric t) x) (J x))
    (hκ : 0 < κ)
    (nc : ∀ t ≤ 0, ∀ p : M, ∀ r : ℝ, 0 < r →
      (∀ y ∈ riemannianBallOf (F.S.metric t) p r, F.S.scalar t y ≤ 1 / r^2) →
      ENNReal.ofReal κ * (ENNReal.ofReal r) ^ n ≤
        riemannianVolumeMeasure (𝓡 n) M (F.S.metric t) (riemannianBallOf (F.S.metric t) p r)) :
    ∃ m k : ℕ, n = 2*m ∧ k ≤ m ∧
      ∃ B : RicciFactor.{u} (2*k) (κ / 4^(m-k)),
        CompactHermitianSymmetric B.flow B.complex ∧ Product.Models B (m-k) F J := by
  exact (Paper.kahler_data F J kahler bk hκ nc).solution.theorem_3_3_product.2

end AncientKRF
end

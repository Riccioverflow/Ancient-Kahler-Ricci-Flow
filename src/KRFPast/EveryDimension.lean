import KRFPast.Inclusive
import KRFDrop.TypeI

/-! # Lemma 3.2 with the hypotheses written out, including dimension zero -/
noncomputable section
open Bundle Manifold Set
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.SolutionBasic
namespace AncientKRF
set_option maxHeartbeats 1200000

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

theorem AncientFlow.KappaSolution.typeI (h : F.KappaSolution J κ) : F.IsTypeI := by
  by_cases hn : n = 0
  · refine ⟨1,zero_lt_one,fun t ht x => ?_⟩
    have e := (h.curvature ht x).2
    rw [finrank_euclideanSpace_fin] at e
    simp only [hn, Nat.cast_zero, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, zero_mul] at e
    exact e.trans (by positivity)
  · let _ : NeZero n := ⟨hn⟩
    let _ : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
    let _ : T2Space (TangentBundle (𝓡 n) M) := inferInstance
    exact h.isTypeI

/-- The hypotheses of Definition 3.1. The power in the volume test is
the real dimension, and the scalar condition is local to the ball. -/
theorem lemma_3_2 (F : AncientFlow (𝓡 n) M) (J : TangentJ (𝓡 n) M)
    (kahler : ∀ t ≤ 0, IsKahler (F.S.metric t) J)
    (bk : ∀ t ≤ 0, ∀ x, ComplexBK (paperRm (F.S.metric t) x) (J x))
    (bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≤ 0, ∀ x, rmNorm (F.S.metric t) x ≤ B)
    (hκ : 0 < κ)
    (nc : ∀ t ≤ 0, ∀ p : M, ∀ r : ℝ, 0 < r →
      (∀ y ∈ riemannianBallOf (F.S.metric t) p r, F.S.scalar t y ≤ 1 / r^2) →
      ENNReal.ofReal κ * (ENNReal.ofReal r) ^ n ≤
        riemannianVolumeMeasure (𝓡 n) M (F.S.metric t) (riemannianBallOf (F.S.metric t) p r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ≤ 0, ∀ x, rmNorm (F.S.metric t) x ≤ C / (1 + |t|) := by
  apply AncientFlow.KappaSolution.typeI (J := J) (κ := κ)
  refine ⟨kahler,bk,bounded,fun t ht => ⟨hκ,fun p r hr test => ?_⟩⟩
  rw [finrank_euclideanSpace_fin]
  exact nc t ht p r hr test

end AncientKRF

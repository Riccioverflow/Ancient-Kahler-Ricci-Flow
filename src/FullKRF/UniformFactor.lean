import FullKRF.BlockCommon
import FullKRF.ModelDecomposition

/-! # Uniform noncollapse on each irreducible model factor -/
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

open CompactBlock Factor

/-- The bound depends only on m and κ. Neither the number nor the
relative scalar scales of the compact factors enter the hypotheses. -/
theorem uniform_factor_noncollapse (m : ℕ) (hκ : 0 < κ) :
    ∃ b : ℝ, 0 < b ∧
      ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
        {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}
        (P : KahlerPresentation F J m) (nc : F.Noncollapsed κ)
        (hs : ∀ x, F.S.scalar 0 x = 1) (S : Decomposition (P.block nc hs)),
        ∀ i, (S.factor i).F.KappaSolution (S.factor i).J b := by
  choose f hf hf' using fun i : Fin m =>
    common.{u} (2*i.val) (div_pos hκ (unitVol_pos (2*(m-i.val))))
  obtain ⟨b,hb,_,hle⟩ := positive_lower f hf hκ
  refine ⟨b,hb,?_⟩
  intro d X _ _ _ _ _ H K P nc hs S i
  let j : Fin m := ⟨P.k,P.lt⟩
  have hn := hf' j (P.block nc hs) rfl (P.noncollapsed nc) S i
  have hd := (S.factor i).sol
  exact ⟨hd.kahler,hd.bk,hd.bounded,(S.factor i).decrease hn hb (hle j)⟩

end Paper
end AncientKRF
end

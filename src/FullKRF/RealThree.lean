import FullKRF.ModelIsometry
import FullKRF.RealRound
import FullKRF.RealSurface
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.Classification

/-! # Lemma 2.3 in real dimension three -/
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
variable [ConnectedSpace M] {f : C^∞⟮𝓡 n,M;ℝ⟯}

theorem lemma_2_3_three (h : RicciShrinker G f) (hd : n = 3) :
    ∃ P : RealPresentation G, P.k = 0 ∨ P.k = 3 ∨ P.k = 2 := by
  have hd' : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 3 := by
    rw [finrank_euclideanSpace_fin,hd]
  rcases normalizedGradientRicciSoliton_solitonModelCovering_trichotomy h.dg hd' with
    ⟨q,hq⟩ | ⟨q,hq⟩ | ⟨q,hq⟩
  · have hx : metricScalarAt G (q 0) = 0 := by
      rw [← metricScalarAt_localPull G q (solitonModelCovering_isLocalDiffeomorph hq),
        ← solitonModelCovering_metric_eq_localPull hq,euclideanMetric_scalarCurvature]
    obtain ⟨P,hk,_⟩ := lemma_2_3_gaussian h hx
    exact ⟨P,Or.inl hk⟩
  · obtain ⟨N,e,he⟩ := round_factor.{u} (k := 3) (by decide)
    obtain ⟨d,hg⟩ := compact_coords N e he
    obtain ⟨P,hk,_⟩ := presentation_of_model h hq (m := 0) hd.symm N d hg
    exact ⟨P,Or.inr (Or.inl hk)⟩
  · obtain ⟨N,e,he⟩ := round_factor.{u} (k := 2) (by decide)
    obtain ⟨d,hg⟩ := line_coords N e he
    obtain ⟨P,hk,_⟩ := presentation_of_model h hq (k := 2) (m := 1) hd.symm N d hg
    exact ⟨P,Or.inr (Or.inr hk)⟩

theorem lemma_2_3_le_three (h : RicciShrinker G f) (hd : n ≤ 3) :
    Nonempty (RealPresentation G) := by
  rcases hd.eq_or_lt with he | hl
  · exact ⟨(lemma_2_3_three h he).choose⟩
  exact lemma_2_3_low h (by omega)

end Paper
end AncientKRF
end

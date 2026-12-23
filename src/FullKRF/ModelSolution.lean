import FullKRF.ParallelSectional
import FullKRF.Uniform
import FullKRF.ModelMinimum

/-! # Canonical model flows as normalized Kähler κ-solutions -/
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

variable {m : ℕ}

theorem KahlerPresentation.bk (P : KahlerPresentation F J m) (h : F.Kahler J) :
    F.HasBK J := fun t ht x =>
  CurvatureTrace.bisectional (P.parallel ht) (P.affine.nonneg t ht x) (h t ht)

theorem KahlerPresentation.solution (P : KahlerPresentation F J m)
    (h : F.Kahler J) (hc : F.Noncollapsed κ) : F.KappaSolution J κ := by
  let : ConnectedSpace M :=
    Function.Surjective.connectedSpace (f := ⇑P.e) P.e.surjective P.e.continuous
  exact KahlerData.solution ⟨h,P.bk h,hc⟩

theorem InKahlerModels.solution (h : InKahlerModels G J m κ) :
    ∃ F : AncientFlow (𝓡 n) M, F.S.metric 0 = G ∧ F.KappaSolution J κ ∧
      Nonempty (KahlerPresentation F J m) := by
  obtain ⟨_,F,rfl,hJ,hc,⟨P⟩⟩ := h
  exact ⟨F,rfl,P.solution hJ hc,⟨P⟩⟩

theorem InKahlerModels.bk (h : InKahlerModels G J m κ) (x : M) : BKAt G J x := by
  obtain ⟨F,rfl,hF,_⟩ := h.solution
  exact hF.bk 0 le_rfl x

theorem InKahlerModels.dim (h : InKahlerModels G J m κ) : n = 2*m := by
  obtain ⟨_,_,_,_,_,⟨P⟩⟩ := h
  exact P.dim

theorem InKahlerModels.canonical (h : InKahlerModels G J m κ) :
    ∃ F : AncientFlow (𝓡 n) M, F.S.metric 0 = G ∧ F.KappaSolution J κ ∧
      ∀ t ≤ 0, ∀ x, F.S.scalar t x ≤ 1 ∧ rmNorm (F.S.metric t) x ≤ 2 * (n:ℝ)^2 := by
  let : ConnectedSpace M := h.connected
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : T2Space (TangentBundle (𝓡 n) M) := inferInstance
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin,h.dim]; have := h.min_dim; omega⟩
  obtain ⟨F,hg,hF,_⟩ := h.solution
  refine ⟨F,hg,hF,?_⟩
  intro t ht x
  have hs := AncientFlow.scalar_monotone_of_bounded hF.kahler hF.bk hF.bounded x
    (mem_Iic.mpr ht) (mem_Iic.mpr le_rfl) ht
  have hu : F.S.scalar t x ≤ 1 :=
    hs.trans_eq (show metricScalarAt (F.S.metric 0) x = 1 by rw [hg,h.1])
  have hb := (AncientFlow.curvature hF.kahler hF.bk ht x).2
  rw [finrank_euclideanSpace_fin] at hb
  exact ⟨hu,hb.trans (mul_le_of_le_one_right (by positivity) hu)⟩

end Paper
end AncientKRF
end

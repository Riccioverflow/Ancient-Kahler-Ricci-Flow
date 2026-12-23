import FullKRF.SolitonProduct
import FullKRF.SolitonDescent
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Identities
import DifferentialGeometry.Geometry.Metric.Product.Completeness
import DifferentialGeometry.Geometry.Metric.Quotient

/-! # Equal Einstein constants give a shrinking gradient soliton even on the quotient -/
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

open DifferentialGeometry.Geometry.Metric.RicciSoliton

/-- The unscaled soliton equation on the time-zero quotient in Theorem 1.2.
The potential is averaged over the finite deck group before descent. -/
theorem RealFlowCover.soliton (P : RealFlowCover F) {c : ℝ}
    (he : ∀ x v w, ricciTensor P.N.g x v w = c * P.N.g.inner x v w) :
    ∃ f : C^∞⟮𝓡 n,M;ℝ⟯, gradientRicciSoliton (F.S.metric 0) f (2*c) := by
  let := P.finite
  obtain ⟨u,hu,_⟩ := Potential.product (m := P.m) he
  apply Potential.descend u hu P.localD P.surj P.pull P.quotient_map
    (coveringDeckGroupDiffeomorph P.localD) (fun a x => rfl)
  intro a
  have h := P.isometry 0 a
  rw [P.pull] at h
  exact h

/-- After the constant metric rescaling the potential can be normalized
as in Definition 2.2. -/
theorem RealFlowCover.shrinking (P : RealFlowCover F) {c : ℝ} (hc : 0 < c)
    (he : ∀ x v w, ricciTensor P.N.g x v w = c * P.N.g.inner x v w) :
    ∃ f, RicciShrinker (scaleMetric (2*c) (by positivity) (F.S.metric 0)) f := by
  let : ConnectedSpace M := P.surj.connectedSpace P.cover.continuous
  obtain ⟨u,hu⟩ := P.soliton he
  have hp : 0 < 2*c := by positivity
  have hs := gradientRicciSoliton_scaleMetric hu (2*c) hp
  rw [div_self hp.ne'] at hs
  obtain ⟨b,hb,_⟩ := gradientRicciSoliton_existsUnique_hamiltonNormalized_add_const hs one_ne_zero
  exact ⟨_,(F.complete 0 le_rfl).scaleMetric _ hp,gradientRicciSoliton_add_const hs b,
    fun x => (hb x).trans (one_mul _)⟩

/-- Every presentation in the paragraph before Definition 2.5 already
carries a complete normalized shrinker, including the zero-dimensional factor. -/
theorem RealPresentation.shrinking (P : RealPresentation G) :
    ∃ f, RicciShrinker G f := by
  let : ConnectedSpace M := P.surj.connectedSpace P.cover.continuous
  let := P.finite
  obtain ⟨u,hu,_⟩ := Potential.product (m := P.m) P.N.einstein
  obtain ⟨f,hf⟩ := Potential.descend u hu P.localD P.surj P.pull P.quotient_map
    (coveringDeckGroupDiffeomorph P.localD) (fun a x => rfl) P.isometry
  norm_num at hf
  have hc := RiemannianMetricComplete.of_coveringMap_localPullMetric _ _
    P.localD P.cover P.surj P.pull
    ((RiemannianMetricComplete.of_compact P.N.g).prod euclideanMetric_complete)
  obtain ⟨b,hb,_⟩ := gradientRicciSoliton_existsUnique_hamiltonNormalized_add_const hf one_ne_zero
  exact ⟨_,hc,gradientRicciSoliton_add_const hf b,fun x => (hb x).trans (one_mul _)⟩

end Paper
end AncientKRF
end

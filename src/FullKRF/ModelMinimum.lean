import FullKRF.UniformMatches
import FullKRF.RealFlatModel

/-! # Positive dimension of the compact part and the empty model spaces in complex dimension at most one -/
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
variable {m : ℕ} {a e ε : ℝ} {x z : M}


theorem KahlerPresentation.pos (P : KahlerPresentation F J m)
    (h : ∀ x, F.S.scalar 0 x = 1) : 0 < P.k := by
  by_contra! hk
  obtain ⟨x⟩ := (inferInstance : Nonempty P.A.X)
  have he := P.scalar (t := 0) le_rfl (x,0)
  rw [h] at he
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2*P.k))) ≤ 1 := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hr : metricScalarAt (P.A.flow.S.metric 0) x = 0 := by
    apply metricScalarAt_eq_zero_of_ricciTensor_eq_zero
    intro v w
    rw [← metricRicciAt_apply_eq_ricciTensor]
    exact FlatModel.ricci_zero (g := P.A.flow.S.metric 0)
      (metricRm04At_eq_zero_of_finrank_le_one _ hd) x v w
  exact one_ne_zero (he.trans hr)

theorem InKahlerModels.min_dim (h : InKahlerModels G J m κ) : 2 ≤ m := by
  obtain ⟨hs,F,hg,_,_,⟨P⟩⟩ := h
  have hp := P.pos (by
    intro x
    change metricScalarAt (F.S.metric 0) x = _
    rw [hg,hs])
  have hl := P.lt
  omega

omit [SigmaCompactSpace M] in
theorem HighModels.low (h : HighModels G J m κ t ε) (hm : m ≤ 1) (x : M) :
    metricScalarAt G x < t := by
  by_contra! hx
  obtain ⟨D⟩ := h x hx
  have hh := D.model.min_dim
  omega

theorem uniformMatches_low (hm : m ≤ 1) (κ : ℝ) : UniformMatches.{u} m κ := by
  intro a _ _
  refine ⟨1,zero_lt_one,?_⟩
  intro η c _ _ _ n _ M _ _ _ _ _ _ G J _ _ h
  have hz (x : {x // c ≤ metricScalarAt G x}) : False := (h.low hm x.val).not_ge x.property
  exact ⟨fun x => (hz x).elim,fun x => (hz x).elim⟩

end Paper
end AncientKRF
end

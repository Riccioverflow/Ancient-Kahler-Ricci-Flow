import FullKRF.RealGaussian
import FullKRF.PointFactor

/-! # The Gaussian presented as a finite quotient with a point factor -/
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
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph

omit [SigmaCompactSpace M] in
theorem presentation_of_euclidean
    (e : M ≃ₘ⟮𝓡 n,𝓡 n⟯ EuclideanSpace ℝ (Fin n)) (he : pullbackMetricCross euclideanMetric e = G) :
    ∃ P : RealPresentation G, P.k = 0 ∧ Subsingleton (coveringDeckGroup P.projection) := by
  obtain ⟨N,hN⟩ := point_factor.{u}
  obtain ⟨z⟩ := (inferInstance : Nonempty N.X)
  let d : N.total n ≃ₘ⟮(𝓡 0).prod (𝓡 n),𝓡 n⟯ EuclideanSpace ℝ (Fin n) :=
    { toFun := Prod.snd
      invFun := fun v => (z,v)
      left_inv := fun p => Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := contMDiff_snd
      contMDiff_invFun := contMDiff_const.prodMk contMDiff_id }
  apply presentation_of_isometry (Nat.zero_add n) N (d.trans e.symm)
  have hi : pullbackMetricCross G e.symm = euclideanMetric := by
    rw [← he,pullbackMetricCross_trans,Diffeomorph.symm_trans_self,pullbackMetricCross_refl]
  rw [← pullbackMetricCross_trans,hi]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [RealFactor.bar,SmoothRiemannianMetric.prod_inner,
    show v.1 = 0 from Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _,
    map_zero,zero_apply,zero_add]
  change euclideanMetric.inner x.2
      (mfderiv ((𝓡 0).prod (𝓡 n)) (𝓡 n) Prod.snd x v)
      (mfderiv ((𝓡 0).prod (𝓡 n)) (𝓡 n) Prod.snd x w) = _
  rw [mfderiv_snd]
  rfl

theorem lemma_2_3_gaussian [ConnectedSpace M] {f : C^∞⟮𝓡 n,M;ℝ⟯}
    (h : RicciShrinker G f) {x : M} (hx : metricScalarAt G x = 0) :
    ∃ P : RealPresentation G, P.k = 0 ∧ Subsingleton (coveringDeckGroup P.projection) := by
  obtain ⟨e,he,_⟩ := h.gaussian hx
  exact presentation_of_euclidean e he

end Paper
end AncientKRF
end

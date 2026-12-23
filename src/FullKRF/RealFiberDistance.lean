import FullKRF.RealFibration
import FullKRF.RealFactorDiameter
import DifferentialGeometry.Geometry.Metric.Product.Completeness
import DifferentialGeometry.Geometry.Metric.DistancePullback
import DifferentialGeometry.Geometry.Metric.Quotient

/-! # Remark 2.8 and the metric projection to the Euclidean orbifold -/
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

open private edistOf_localPullMetric_le from DifferentialGeometry.Geometry.Metric.DistancePullback
attribute [local instance] RealPresentation.finite

omit [SigmaCompactSpace M]
namespace RealPresentation
variable (P : RealPresentation G)

omit [T2Space M] in
theorem projection_le (x y : P.N.total P.m) :
    riemannianEDistOf G (P.projection x) (P.projection y) ≤
      riemannianEDistOf (P.N.bar P.m) x y := by
  have h := edistOf_localPullMetric_le G P.projection P.localD x y
  rw [P.pull] at h
  exact h

omit [T2Space M] in
theorem base_le (x y : M) :
    edist (P.bundleMap x) (P.bundleMap y) ≤ riemannianEDistOf G x y := by
  obtain ⟨z,rfl⟩ := P.surj x
  apply le_edistOf_of_coveringMap_localPullMetric _ _ P.localD P.cover P.pull
  intro w hw
  rw [← hw,P.commutes,P.commutes]
  refine le_trans ?_ (riemannianEDistOf_snd_le_prod P.N.g euclideanMetric z w)
  rw [riemannianEDistOf_euclideanMetric,edist_dist,edist_dist]
  exact ENNReal.ofReal_le_ofReal (Atlas.dist_le P.baseAction z.2 w.2)

omit [T2Space M] in
theorem submetry (x : M) (q : P.Base) :
    ∃ y : M, P.bundleMap y = q ∧ riemannianEDistOf G x y = edist (P.bundleMap x) q := by
  obtain ⟨⟨a,v⟩,rfl⟩ := P.surj x
  obtain ⟨z,rfl⟩ := Atlas.pr_surj P.baseAction q
  obtain ⟨b,hb⟩ := Atlas.dist_min P.baseAction v z
  let y := P.projection (a,P.baseAction b z)
  have hy : P.bundleMap y = Atlas.pr P.baseAction z := (P.commutes _).trans (Atlas.pr_act P.baseAction b z)
  refine ⟨y,hy,le_antisymm ?_ (by rw [← hy]; exact P.base_le _ _)⟩
  refine (P.projection_le (a,v) (a,P.baseAction b z)).trans_eq ?_
  rw [RealFactor.bar,riemannianEDistOf_prod_right,riemannianEDistOf_euclideanMetric,
    P.commutes,edist_dist,edist_dist]
  exact congrArg ENNReal.ofReal hb.symm

end RealPresentation

omit [T2Space M] in
/-- Remark 2.8 in pairwise distance form for every fiber. -/
theorem remark_2_8 (P : RealPresentation G) (x y : M)
    (h : P.bundleMap x = P.bundleMap y) :
    riemannianEDistOf G x y ≤ ENNReal.ofReal (Real.sqrt (2*((n:ℝ)-1)) * Real.pi) := by
  obtain ⟨z,hz⟩ := Atlas.pr_surj P.baseAction (P.bundleMap y)
  have hx : x ∈ P.bundleMap ⁻¹' {P.pr z} := h.trans hz.symm
  have hy : y ∈ P.bundleMap ⁻¹' {P.pr z} := hz.symm
  rw [P.fiber z] at hx hy
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  refine (P.projection_le (a,z) (b,z)).trans ?_
  rw [RealFactor.bar,riemannianEDistOf_prod_left]
  apply (P.N.diameter a b).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
  apply Real.sqrt_le_sqrt
  have hkn : (P.k:ℝ) ≤ n := by exact_mod_cast (show P.k ≤ n by have := P.dim; omega)
  linarith

end Paper
end AncientKRF
end

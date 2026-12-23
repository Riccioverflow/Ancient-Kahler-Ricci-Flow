import KRFSphere.Shrinker
import DifferentialGeometry.Geometry.Metric.RicciSoliton.SurfaceCompactness
import Mathlib.LinearAlgebra.Determinant

/-! # A sphere-free approximation of a nonflat shrinker has real dimension at least four -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF.Sphere
set_option maxHeartbeats 1600000
open scoped Eternal
open DifferentialGeometry.Geometry.Metric.RicciSoliton

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {n : ℕ} {P : PointedRiemannianManifold.{u} (𝓡 n)}
  {B : TangentJ (𝓡 n) P.M} {V : ℕ → TangentJ (𝓡 n) P.M}

theorem even_of_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) (hs : ∀ v, A (A v) = -v) :
    Even (Module.finrank ℝ E) := by
  by_contra hn
  have ho := Nat.not_even_iff_odd.mp hn
  have h : A.comp A = (-1:ℝ) • (1 : E →ₗ[ℝ] E) := by
    ext v
    simp [hs]
  have he := congrArg LinearMap.det h
  rw [LinearMap.det_comp,LinearMap.det_smul,map_one,mul_one,ho.neg_one_pow] at he
  nlinarith [sq_nonneg (LinearMap.det A)]

theorem kahler_even {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
    {g : SmoothRiemannianMetric (𝓡 n) X} {J : TangentJ (𝓡 n) X}
    (hk : IsKahler g J) (x : X) : Even n := by
  let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := J x
  simpa only [finrank_euclideanSpace_fin] using even_of_complex A (hk.square x)

variable {u : C^∞⟮𝓡 n, P.M; ℝ⟯}

theorem Shrinker.compact_surface (h : Shrinker P B u) (hn : n = 2) :
    CompactSpace P.M := by
  let : ConnectedSpace P.M := h.connected
  apply gradientRicciSoliton_compactSpace_of_finrank_eq_two_of_not_isGaussian
    (by rw [finrank_euclideanSpace_fin,hn]) h.complete h.soliton zero_lt_one
  intro hG
  obtain ⟨x,hx,_⟩ := h.nonflat
  exact hx.ne' (isGaussianGradientRicciSoliton_scalarCurvature_eq_zero hG x)

theorem Shrinker.four_le (h : Shrinker P B u) (ha : SphereFreeApproximation P B V) :
    4 ≤ n := by
  have he := kahler_even h.kahler P.basepoint
  have hn : n ≠ 2 := fun e => ha.noncompact (h.compact_surface e)
  have hne : ¬n ≤ 1 := by
    intro hs
    obtain ⟨x,_,hx⟩ := h.nonflat
    exact hx (metricRm04At_eq_zero_of_finrank_le_one _
      (by rw [finrank_euclideanSpace_fin]; exact hs) _)
  obtain ⟨k,hk⟩ := he
  omega

end AncientKRF.Sphere
end

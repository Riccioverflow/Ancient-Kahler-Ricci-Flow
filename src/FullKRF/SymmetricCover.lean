import FullKRF.RealModuli
import KRFRank.SurfaceScalar
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

/-! # A single slice covered by a compact symmetric space times Euclidean space -/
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
open DifferentialGeometry.Geometry.Operator
omit [SigmaCompactSpace M]

/-- Point symmetries force the scalar curvature to be constant. -/
theorem GlobalSymmetry.scalar [ConnectedSpace M] {g : SmoothRiemannianMetric (𝓡 n) M}
    (hs : GlobalSymmetry g) (x y : M) :
    metricScalarAt g x = metricScalarAt g y := by
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let f := metricScalarAt g
  have hd : MDifferentiable (𝓡 n) 𝓘(ℝ,ℝ) f := (metricScalar_smooth g).mdifferentiable (by simp)
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace (f := f)
    (isLocallyConstant_of_mfderiv_eq_zero hd ?_) x y
  intro p
  obtain ⟨s,hp,_,hn,hi⟩ := hs p
  have he : f ∘ s = f := by
    funext z
    exact (metricScalar_cross g s z).symm.trans (congrArg (fun G => metricScalarAt G z) hi)
  apply ContinuousLinearMap.ext
  intro v
  have hh := congrArg (fun u => (mfderiv (𝓡 n) 𝓘(ℝ,ℝ) u p v : ℝ)) he
  rw [mfderiv_comp_apply p (hd _) (s.contMDiff.mdifferentiable (by simp) _)] at hh
  let L (q : M) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := mfderiv (𝓡 n) 𝓘(ℝ,ℝ) f q
  change L (s p) (mfderiv (𝓡 n) (𝓡 n) s p v) = L p v at hh
  rw [hn,hp,map_neg] at hh
  change L p v = 0
  linarith only [hh]

/-- A symmetric compact space in a single slice, allowing any metric
scales on its factors. -/
structure SymmetricFactor (k : ℕ) where
  X : Type u
  [top : TopologicalSpace X]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin k)) X]
  [manifold : IsManifold (𝓡 k) ∞ X]
  [separated : T2Space X]
  [compact : CompactSpace X]
  [simply : SimplyConnectedSpace X]
  g : SmoothRiemannianMetric (𝓡 k) X
  symm : GlobalSymmetry g

attribute [instance] SymmetricFactor.top SymmetricFactor.charts SymmetricFactor.manifold
  SymmetricFactor.separated SymmetricFactor.compact SymmetricFactor.simply

/-- A Riemannian universal covering of a slice by a symmetric space times
Euclidean space. No finiteness assumption is made on the deck group. -/
structure SymmetricCover (g : SmoothRiemannianMetric (𝓡 n) M) where
  k : ℕ
  m : ℕ
  dim : k + m = n
  N : SymmetricFactor.{u} k
  projection : N.X × EuclideanSpace ℝ (Fin m) → M
  localD : IsLocalDiffeomorph ((𝓡 k).prod (𝓡 m)) (𝓡 n) ∞ projection
  surj : Function.Surjective projection
  cover : IsCoveringMap projection
  pull : localPullMetric g projection localD =
    N.g.prod (euclideanMetric (E := EuclideanSpace ℝ (Fin m)))

theorem SymmetricCover.scalar (P : SymmetricCover G) (x y : M) :
    metricScalarAt G x = metricScalarAt G y := by
  obtain ⟨a,rfl⟩ := P.surj x
  obtain ⟨b,rfl⟩ := P.surj y
  rw [← metricScalarAt_localPull G P.projection P.localD a,
    ← metricScalarAt_localPull G P.projection P.localD b,
    P.pull,metricScalarAt_productMetric,metricScalarAt_productMetric,
    euclideanMetric_scalarCurvature,euclideanMetric_scalarCurvature,
    P.N.symm.scalar a.1 b.1]

def RealPresentation.toSymmetricCover (P : RealPresentation G) : SymmetricCover G :=
  ⟨P.k,P.m,P.dim,{ X := P.N.X, g := P.N.g, symm := P.N.symm },
    P.projection,P.localD,P.surj,P.cover,P.pull⟩

end Paper
end AncientKRF
end

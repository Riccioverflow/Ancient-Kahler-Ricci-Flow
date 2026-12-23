import KRFSphere.Compact
import KRFSphere.Push
import KRFComplex.Result

/-! # Common geometric conclusions for the two kinds of backward limits -/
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

/-- All the geometric conclusions needed about the nonflat limit. -/
structure Shrinker (P : PointedRiemannianManifold.{u} (𝓡 n))
    (B : TangentJ (𝓡 n) P.M) (u : C^∞⟮𝓡 n, P.M; ℝ⟯) : Prop where
  connected : ConnectedSpace P.M
  complete : RiemannianMetricComplete P.metric
  kahler : IsKahler P.metric B
  bk : ∀ x, BKAt P.metric B x
  soliton : gradientRicciSoliton P.metric u 1
  sublevel : ∀ b : ℝ, IsCompact {x | u x ≤ b}
  bounded : ∃ C > (0:ℝ), ∀ x, rmNorm P.metric x ≤ C
  nonflat : ∃ x, 0 < metricScalarAt P.metric x ∧ metricRm04At P.metric x ≠ 0

/-- When the source admits a strictly plurisubharmonic function, the
approximating structures rule out nonconstant entire curves in fixed compact sets.
This assertion concerns Vᵢ, and makes no assertion about curves for B itself. -/
structure SphereFreeApproximation (P : PointedRiemannianManifold.{u} (𝓡 n))
    (B : TangentJ (𝓡 n) P.M) (V : ℕ → TangentJ (𝓡 n) P.M) : Prop where
  noncompact : ¬CompactSpace P.M
  smooth : Parallel.SmoothCharts V B
  square : ∀ K : Set P.M, IsCompact K → ∀ᶠ i in atTop, ∀ x ∈ K,
    ∀ v, V i x (V i x v) = -v
  constant : ∀ K : Set P.M, IsCompact K → ∀ᶠ i in atTop,
    ∀ v : ℂ → P.M, Holomorphic (V i) v → (∀ z, v z ∈ K) → ∀ x y, v x = v y

theorem approximation [NeZero n]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsManifold (𝓡 n) ∞ X] [T2Space X]
    {h : SmoothRiemannianMetric (𝓡 n) X} {U : TangentJ (𝓡 n) X} {ρ : X → ℝ}
    (hk : IsKahler h U) (hr : StrictPSH h U ρ)
    (hs : Parallel.SmoothCharts V B)
    (D : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) P.M X ∞)
    (hd : ∀ K : Set P.M, IsCompact K → ∀ᶠ i in atTop,
      K ⊆ (D i).source ∧ ∀ x ∈ K, ∀ v,
        mfderiv (𝓡 n) (𝓡 n) (D i) x (V i x v) =
          U (D i x) (mfderiv (𝓡 n) (𝓡 n) (D i) x v)) :
    SphereFreeApproximation P B V := by
  refine ⟨?_,hs,?_,?_⟩
  · intro hc
    let : Nonempty P.M := ⟨P.basepoint⟩
    obtain ⟨i,hi,_⟩ := (hd univ isCompact_univ).exists
    exact hr.noncompact_chart (D i) hi hc
  · intro K hK
    filter_upwards [hd K hK] with i hi x hx v
    have hD := PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (D i) (hi.1 hx)
    apply (hD.mfderivToContinuousLinearEquiv (by simp)).injective
    change mfderiv (𝓡 n) (𝓡 n) (D i) x _ = mfderiv (𝓡 n) (𝓡 n) (D i) x _
    rw [hi.2 x hx,hi.2 x hx,hk.square,map_neg]
  · intro K hK
    filter_upwards [hd K hK] with i hi v hv hvK
    exact constant_in_chart (φ := D i) hk hr hK
      (fun _ hy => (PartialDiffeomorph.isLocalDiffeomorphAt
        (𝓡 n) (𝓡 n) ∞ (D i) (hi.1 hy)).contMDiffAt)
      (fun _ hx _ hy he => (D i).injOn (hi.1 hx) (hi.1 hy) he)
      hi.2 hv hvK

end AncientKRF.Sphere
end

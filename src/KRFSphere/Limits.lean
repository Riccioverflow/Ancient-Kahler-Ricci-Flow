import KRFSphere.Push
import KRFComplex.Result

/-! # Transferring the sphere obstruction through the actual comparison maps -/
noncomputable section
open Bundle Manifold Filter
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
namespace AncientKRF
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  {B : Train F J κ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

open Set

variable (c : Seed B) {g : SmoothRiemannianMetric (𝓡 n) M} {ρ : M → ℝ}

/-- The neighborhood of K can vary with i. The bound on the potential can
also vary with i, so no uniform control of the potential at infinity is needed. -/
theorem comparison_excludes_curves (hk : IsKahler g J) (hr : Sphere.StrictPSH g J ρ)
    {K : Set (space c).M} (hK : IsCompact K) :
    ∀ᶠ i in atTop, ∀ v : ℂ → (space c).M, Sphere.Holomorphic (pulledJ c i) v →
      (∀ z, v z ∈ K) → ∀ x y, v x = v y := by
  obtain ⟨_,_,h⟩ := local_pullbacks c 0 zero_lt_one
  filter_upwards [h K hK] with i hi v hv hvs
  obtain ⟨_,U,_,hs,hd,hl,_,hj⟩ := hi
  let D : PartialDiffeomorph (𝓡 n) (𝓡 n) (space c).M M ∞ :=
    (maps c).partialDiffeomorph (diag c i)
  exact Sphere.constant_in_chart (φ := compare c i) hk hr hK
    (fun y hy => (hl ⟨y,hs hy⟩).contMDiffAt)
    (fun _ hx _ hy he => D.injOn (hd (hs hx)) (hd (hs hy)) he)
    (fun _ hy => hj _ (hs hy)) hv hvs

/-- In particular, any pointwise limit of such deformations on the
subsequence used by the smooth Kähler shrinker must be constant. -/
theorem constant_limit_of_curves (hk : IsKahler g J) (hr : Sphere.StrictPSH g J ρ)
    {K : Set (space c).M} (hK : IsCompact K) {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    {v : ℕ → ℂ → (space c).M} {w : ℂ → (space c).M}
    (hv : ∀ᶠ i in atTop, Sphere.Holomorphic (pulledJ c (ψ i)) (v i) ∧ ∀ z, v i z ∈ K)
    (hw : ∀ z, Tendsto (fun i => v i z) atTop (𝓝 (w z))) (x y : ℂ) : w x = w y := by
  by_contra hh
  obtain ⟨i,hi,⟨ha,hb⟩,hn⟩ := ((hψ.tendsto_atTop.eventually
    (comparison_excludes_curves c hk hr hK)).and
      (hv.and (Sphere.eventually_distinct hh (hw x) (hw y)))).exists
  exact hn (hi (v i) ha hb x y)

end Backward
end AncientKRF
end

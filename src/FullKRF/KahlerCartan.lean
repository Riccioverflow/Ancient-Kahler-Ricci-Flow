import FullKRF.CrossCartan
import KRFSurface.Symmetry

/-! # A complex tangent match extends to a global holomorphic isometry -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M]


namespace Paper.Cross
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] {k : SmoothRiemannianMetric (𝓡 n) N}
open Geodesic.Naturality.LocalIsometry

local notation "I" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) M} {p : M} {s r : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M}

open Filter TopologicalSpace
open scoped Topology

variable {U : Set M} {a b : M → N}



local notation "En" => EuclideanSpace ℝ (Fin n)


attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem kahler_cartan [NeZero n] [CompactSpace M] [CompactSpace N] [SimplyConnectedSpace M]
    [SimplyConnectedSpace N] (h : Symmetry.ParallelRadial g) (h' : Symmetry.ParallelRadial k)
    {J : TangentJ (𝓡 n) M} {K : TangentJ (𝓡 n) N} (hj : IsKahler g J) (hk : IsKahler k K)
    {q : N} (L : En ≃L[ℝ] En)
    (hi : ∀ v w : En, k.inner q (L v) (L w) = g.inner p v w)
    (hr : ∀ v w u : En, Symmetry.radial k q (L v) (L w) (L u) = Symmetry.radial g p v w u)
    (hJ : ∀ v : En, L (J p v) = K q (L v)) :
    ∃ f : M ≃ₘ⟮𝓡 n,𝓡 n⟯ N, f p = q ∧ (mfderiv I I f p : En →L[ℝ] En) = L.toContinuousLinearMap ∧
      pullbackMetricCross k f = g ∧ ∀ x v, mfderiv I I f x (J x v) = K (f x) (mfderiv I I f x v) := by
  obtain ⟨f,hp,hd,hf⟩ := cartan h h' L hi hr
  refine ⟨f,hp,hd,hf,?_⟩
  have h₁ := Descent.kahler_cross f hk
  rw [hf] at h₁
  have he : Descent.cross f K p = J p := by
    apply LinearMap.ext
    intro v
    apply L.injective
    let D : En →L[ℝ] En := mfderiv I I f p
    let A (y : N) : Module.End ℝ En := K y
    have hh : D (Descent.cross f K p v) = A (f p) (D v) := Descent.cross_apply f K p v
    rw [show D = L.toContinuousLinearMap from hd,hp] at hh
    exact hh.trans (hJ v).symm
  have ht := Parallel.kahler_unique h₁ hj he
  intro x v
  rw [← ht]
  exact Descent.cross_apply _ _ _ _

end Paper.Cross
end AncientKRF
end

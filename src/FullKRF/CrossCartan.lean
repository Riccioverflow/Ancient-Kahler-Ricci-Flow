import FullKRF.CrossGlobal
import FullKRF.CrossInverse

/-! # Global Cartan extension with a specified value and differential -/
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

theorem cartan [NeZero n] [CompactSpace M] [CompactSpace N] [SimplyConnectedSpace M]
    [SimplyConnectedSpace N] (h : Symmetry.ParallelRadial g) (h' : Symmetry.ParallelRadial k)
    {q : N} (L : En ≃L[ℝ] En)
    (hi : ∀ v w : En, k.inner q (L v) (L w) = g.inner p v w)
    (hr : ∀ v w u : En, Symmetry.radial k q (L v) (L w) (L u) = Symmetry.radial g p v w u) :
    ∃ f : M ≃ₘ⟮𝓡 n,𝓡 n⟯ N, f p = q ∧ (mfderiv I I f p : En →L[ℝ] En) = L.toContinuousLinearMap ∧
      pullbackMetricCross k f = g := by
  obtain ⟨a,hp,hL,ha⟩ := develop h h' L hi hr
  have hi' (v w : En) : g.inner p (L.symm v) (L.symm w) = k.inner q v w := by
    rw [← hi,ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
  have hr' (v w u : En) : Symmetry.radial g p (L.symm v) (L.symm w) (L.symm u) =
      Symmetry.radial k q v w u := by
    rw [← hr,ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨d,hq,hD,hd⟩ := develop h' h L.symm hi' hr'
  let f : M ≃ₘ⟮𝓡 n,𝓡 n⟯ N :=
    { toFun := a
      invFun := d
      left_inv := left_inv L ha hd hp hq hL hD
      right_inv := left_inv L.symm hd ha hq hp hD hL
      contMDiff_toFun := (show IsLocalDiffeomorph I I ∞ a from fun x => (ha x).1).contMDiff
      contMDiff_invFun := (show IsLocalDiffeomorph I I ∞ d from fun x => (hd x).1).contMDiff }
  refine ⟨f,hp,hL,?_⟩
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [pullbackMetricCross_inner]
  exact ((ha x).2 _ _).symm

end Paper.Cross
end AncientKRF
end

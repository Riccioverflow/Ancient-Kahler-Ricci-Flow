import FullKRF.PicRicKernel
import FullKRF.PicNullDerivative
import KRFRank.NewtonRicci
import DifferentialGeometry.Geometry.Connection.CovariantDerivativeSupport

/-! # Covariant invariance of the Ricci kernel at every negative time -/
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

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

namespace Jacobi
open CovariantDerivative Soliton.Newton
open DifferentialGeometry.Geometry.TensorField
open HomBundle HomBundle.General
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)

theorem ric_jet_zero [NeZero n] (h : WeakPIC2 F) (ht : t < 0)
    {u : Tx} (hu : u ∈ (ricciSharp (gₜ) x).ker) (v w : Tx) :
    dRic (gₜ) x v u w = 0 := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis (gₜ) x
  rw [dRic_frame e he]
  apply Finset.sum_eq_zero
  intro i _
  rw [dRm_skew (gₜ) x v (e i) u,
    null_derivative h ht ((ker_planes (h t ht.le x) u).mp hu (e i)),neg_zero]

theorem flow_invariant_kernel [NeZero n] (h : WeakPIC2 F) (ht : t < 0) :
    IsCovariantlyInvariantSubmoduleFamily (leviCivitaConnection (gₜ))
      (fun y => (ricciSharp (gₜ) y).ker) := by
  intro Y U ho hy z hz v
  let R := raised (gₜ)
  let lc := leviCivitaConnection (gₜ)
  let Y' : SmoothField Iₙ M := ⟨fun z => R z (Y z),R.contMDiff.clm_bundle_apply Y.contMDiff⟩
  have h0 : lc Y' z v = 0 := by
    apply CovariantDerivative.eq_zero_of_eventuallyEq_zero
    filter_upwards [ho.mem_nhds hz] with y hy'
    exact LinearMap.mem_ker.mp (hy y hy')
  have hd : homBundleCovariantDerivativeGen Iₙ M Eₙ (TangentSpace Iₙ) Eₙ (TangentSpace Iₙ) lc lc R z v (Y z) =
      lc Y' z v - R z (lc Y z v) :=
    homBundleCovariantDerivativeGen_apply Iₙ M Eₙ (TangentSpace Iₙ) Eₙ (TangentSpace Iₙ) lc lc R Y z v
  have hn : homBundleCovariantDerivativeGen Iₙ M Eₙ (TangentSpace Iₙ) Eₙ (TangentSpace Iₙ) lc lc R z v (Y z) = 0 := by
    apply inner_ext_at (gₜ) z
    intro w
    rw [map_zero,zero_apply]
    exact (cov_raised (g := gₜ) z v (Y z) w).trans (ric_jet_zero h ht (hy z hz) v w)
  rw [hd,h0,zero_sub,neg_eq_zero] at hn
  exact LinearMap.mem_ker.mpr hn

end Jacobi

end Deform

end Isotropic

end Paper
end AncientKRF
end

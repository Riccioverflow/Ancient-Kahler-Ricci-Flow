import KRFSphere.ExactMap
import KRFRank.Leaves
import KRFFactor.Block
import KRFRank.Obstruction

/-! # Compact positive factors cannot be larger than the compact block of the splitting -/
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
universe u v w
namespace AncientKRF.Factor
set_option maxHeartbeats 3000000
variable {n : ℕ}
open scoped Eternal
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {J : TangentJ (𝓡 n) M}
variable {m : ℕ}
  {X : Type v} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
  [IsManifold (𝓡 m) ∞ X] {U : TangentJ (𝓡 m) X}
variable {j : ℕ}
  {Z : Type w} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin j)) Z]
  [IsManifold (𝓡 j) ∞ Z] [T2Space Z] [SigmaCompactSpace Z]
  {P : AncientFlow (𝓡 j) Z} {W : TangentJ (𝓡 j) Z}

open Whole Backward
open Product
set_option backward.isDefEq.respectTransparency false
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply


variable {d k : ℕ} {c : ℝ} {C : RicciFactor.{w} d c}
open Sphere

theorem compact_factor_bound [CompactSpace C.N] (hm : Product.Models C k P W)
    (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ Z) (hj : Preserves e W J U)
    (hu : ∀ y v, U y (U y v) = -v)
    {Q : SmoothRiemannianMetric (𝓡 m) X} (hQ : ExactForm Q U) :
    d ≤ n := by
  obtain ⟨φ,hφ⟩ := hm.leaves
  let i : C.N → Z := fun x => φ (x,0)
  have hi : HolomorphicImmersion (C.flow.S.metric 0) C.complex (P.S.metric 0) W i := hφ 0
  let l := e.symm ∘ i
  let R := (𝓡 n).prod (𝓡 m)
  have hl : ContMDiff (𝓡 d) R ∞ l := e.symm.contMDiff.comp hi.smooth
  have eq : (e ∘ l) = i := by funext x; exact e.apply_symm_apply _
  rw [← eq] at hi
  have hd (x : C.N) (v : TangentSpace (𝓡 d) x) :
      mfderiv (𝓡 d) (𝓡 j) (e ∘ l) x v =
        mfderiv R (𝓡 j) e (l x) (mfderiv (𝓡 d) R l x v) :=
    mfderiv_comp_apply x (e.contMDiff.mdifferentiableAt (by decide))
      (hl.mdifferentiableAt (by decide)) v
  have hj' (x : C.N) (v : TangentSpace (𝓡 d) x) :
      mfderiv (𝓡 d) (𝓡 m) (Prod.snd ∘ l) x (C.complex x v) =
        U (l x).2 (mfderiv (𝓡 d) (𝓡 m) (Prod.snd ∘ l) x v) := by
    have ht := hi.complex x v
    rw [hd,hd,Function.comp_apply,← hj] at ht
    have he := (e.mfderivToContinuousLinearEquiv (by decide) (l x)).injective ht
    rw [mfderiv_comp x mdifferentiableAt_snd (hl.mdifferentiableAt (by decide)),mfderiv_snd]
    exact congrArg Prod.snd he
  let x := Classical.arbitrary C.N
  have hq : Dolbeault.Exact Q U := hQ
  have he := hq.derivative_zero hu (C.solution.kahler 0 le_rfl)
    (contMDiff_snd.comp hl) hj' x
  rw [mfderiv_comp x mdifferentiableAt_snd (hl.mdifferentiableAt (by decide)),mfderiv_snd] at he
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearMap.fst ℝ _ _).comp (mfderiv (𝓡 d) R l x).toLinearMap
  have hin : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hz : mfderiv (𝓡 d) R l x v = 0 := Prod.ext hv (DFunLike.congr_fun he v)
    apply hi.injective_derivative
    rw [hd,hz,map_zero,map_zero]
  simpa only [finrank_euclideanSpace_fin] using LinearMap.finrank_le_finrank_of_injective hin

end AncientKRF.Factor
end

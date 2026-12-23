import FullKRF.HomotopyIntegral
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Injective

/-! # Smooth dependence of a local inverse with a manifold parameter -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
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
namespace ShortArc
omit [SigmaCompactSpace M]
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
open DifferentialGeometry.Topology.Manifold


omit [T2Space M] in
theorem pair_local {F : M × 𝔼 → M}
    (hf : ContMDiff ((𝓡 n).prod (𝓡 n)) (𝓡 n) ∞ F)
    (p : M) (u : 𝔼)
    (h : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (fun w => F (p,w)) u) :
    IsLocalDiffeomorphAt ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z => (z.1,F z)) (p,u) := by
  apply isLocalDiffeomorphAt_of_injective_mfderiv
    (contMDiff_fst.prodMk hf).contMDiffOn isOpen_univ (mem_univ _) rfl
  have hd := hf.mdifferentiable (by simp) (p,u)
  have he : mfderiv ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) (fun z => (z.1,F z)) (p,u) =
      (ContinuousLinearMap.fst ℝ 𝔼 𝔼).prod
        (mfderiv ((𝓡 n).prod (𝓡 n)) (𝓡 n) F (p,u)) :=
    ((hasMFDerivAt_fst (p,u)).prodMk hd.hasMFDerivAt).mfderiv
  rw [he]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hv₁ : v.1 = 0 := congrArg Prod.fst hv
  have hv₂ : mfderiv ((𝓡 n).prod (𝓡 n)) (𝓡 n) F (p,u) v = 0 := congrArg Prod.snd hv
  have hz : mfderiv (𝓡 n) (𝓡 n) (F ∘ fun w => (p,w)) u v.2 = 0 := by
    have hi : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (fun w : 𝔼 => (p,w)) :=
      contMDiff_const.prodMk contMDiff_id
    rw [mfderiv_comp u hd (hi.mdifferentiable (by simp) u),mfderiv_prod_right]
    change mfderiv ((𝓡 n).prod (𝓡 n)) (𝓡 n) F (p,u) (0,v.2) = 0
    nth_rw 1 [← hv₁]
    exact hv₂
  exact Prod.ext hv₁ ((h.mfderivToContinuousLinearEquiv (by simp)).injective
    (hz.trans (map_zero _).symm))

end ShortArc

end Paper
end AncientKRF
end

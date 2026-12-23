import FullKRF.LeafOperators
import FullKRF.ProductCoordinates

/-! # Curvature operators on a leaf and across its perpendicular complement -/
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

open CurvatureTrace
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace LeafProduct
omit [SigmaCompactSpace M]
variable (P : LeafProduct G) (x : M)
local notation "V" => TangentSpace (𝓡 n) x

theorem split_curv (u v w : V) :
    P.splitT x (operator G x u v w) =
      (operator P.g (P.e.symm x).1 (P.pr x u) (P.pr x v) (P.pr x w),
       operator P.h (P.e.symm x).2 (P.splitT x u).2 (P.splitT x v).2 (P.splitT x w).2) := by
  have h := riemannOp_pullbackMetricCross (P.g.prod P.h) P.e.symm x u v w
  rw [P.inverse_metric,riemannOp_productMetric,← P.splitT_apply,← P.splitT_apply,
    ← P.splitT_apply,← P.splitT_apply] at h
  exact h

theorem pr_curv (u v w : V) :
    P.pr x (operator G x u v w) =
      operator P.g (P.e.symm x).1 (P.pr x u) (P.pr x v) (P.pr x w) :=
  congrArg Prod.fst (P.split_curv x u v w)

theorem inc_curv (u v : V) (w : TangentSpace (𝓡 P.d) (P.e.symm x).1) :
    operator G x u v (P.inc x w) =
      P.inc x (operator P.g (P.e.symm x).1 (P.pr x u) (P.pr x v) w) := by
  apply (P.splitT x).injective
  rw [P.split_curv,P.pr_inc,P.splitT_inc,P.splitT_inc,map_zero]

theorem cross_zero (u : TangentSpace (𝓡 P.d) (P.e.symm x).1) (v w : V)
    (hv : P.pr x v = 0) : operator G x (P.inc x u) v w = 0 := by
  apply (P.splitT x).injective
  rw [P.split_curv,hv,P.splitT_inc]
  simp only [map_zero,LinearMap.zero_apply]
  rfl

end LeafProduct

omit [SigmaCompactSpace M] [T2Space M] in
theorem MarkedFactors.deriv_proj {m : ℕ} (D : MarkedFactors G J m) (i : Fin D.count)
    (x : M) (v : TangentSpace (𝓡 n) x) :
    mfderiv (𝓡 n) (𝓡 (D.B i).d) (D.proj i) x v = (D.B i).pr x v := by
  let P := D.B i
  let f : M → P.Z := fun y => (P.e.symm y).2
  have hf : ContMDiff (𝓡 n) (𝓡 P.l) ∞ f := contMDiff_snd.comp P.e.symm.contMDiff
  have h : mfderiv (𝓡 n) ((𝓡 P.d).prod (𝓡 P.l)) P.e.symm x v =
      (mfderiv (𝓡 n) (𝓡 P.d) (D.proj i) x v, mfderiv (𝓡 n) (𝓡 P.l) f x v) :=
    DFunLike.congr_fun (mfderiv_prodMk ((D.proj_smooth i).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))) v
  rw [← P.splitT_apply] at h
  exact (congrArg Prod.fst h).symm

end Paper
end AncientKRF
end

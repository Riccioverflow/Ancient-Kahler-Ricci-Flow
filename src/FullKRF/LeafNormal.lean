import FullKRF.LeafOperators
import DifferentialGeometry.Geometry.Metric.Comparison.LocalDistanceComparison

/-! # The complementary coordinate measures the exact distance from a projected leaf -/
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

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace LeafProduct
omit [SigmaCompactSpace M]
variable (P : LeafProduct G)

def other (x : M) : P.Z := (P.e.symm x).2

omit [T2Space M] in
theorem other_smooth : ContMDiff (𝓡 n) (𝓡 P.l) ∞ P.other :=
  contMDiff_snd.comp P.e.symm.contMDiff

omit [T2Space M] in
theorem other_deriv (x : M) (v : TangentSpace (𝓡 n) x) :
    mfderiv (𝓡 n) (𝓡 P.l) P.other x v = (P.splitT x v).2 := by
  let f := fun y => (P.e.symm y).1
  have hf : ContMDiff (𝓡 n) (𝓡 P.d) ∞ f := contMDiff_fst.comp P.e.symm.contMDiff
  have h : mfderiv (𝓡 n) ((𝓡 P.d).prod (𝓡 P.l)) P.e.symm x v =
      (mfderiv (𝓡 n) (𝓡 P.d) f x v,mfderiv (𝓡 n) (𝓡 P.l) P.other x v) :=
    DFunLike.congr_fun (mfderiv_prodMk (hf.mdifferentiableAt (by simp))
      (P.other_smooth.mdifferentiableAt (by simp))) v
  rw [← P.splitT_apply] at h
  exact (congrArg Prod.snd h).symm

theorem other_metric (x : M) (v : TangentSpace (𝓡 n) x) :
    P.h.inner (P.other x) (mfderiv (𝓡 n) (𝓡 P.l) P.other x v)
      (mfderiv (𝓡 n) (𝓡 P.l) P.other x v) =
    G.inner x v v - P.g.inner (P.e.symm x).1 (P.pr x v) (P.pr x v) := by
  rw [P.other_deriv,P.split_inner]
  exact (add_sub_cancel_left _ _).symm

omit [T2Space M] in
theorem other_dist (q y : M) :
    riemannianEDistOf G (P.leaf q (P.e.symm y).1) y =
      riemannianEDistOf P.h (P.other q) (P.other y) := by
  change riemannianEDistOf G (P.e ((P.e.symm y).1,(P.e.symm q).2)) y = _
  rw [P.dist,P.e.symm_apply_apply]
  exact riemannianEDistOf_prod_right _ _ _ _ _

end LeafProduct

end Paper
end AncientKRF
end

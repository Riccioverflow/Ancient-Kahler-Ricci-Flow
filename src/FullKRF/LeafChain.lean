import FullKRF.LeafOperators
import FullKRF.MarkedFactors

/-! # The tangent inclusion is the differential along every parallel leaf -/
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
omit [SigmaCompactSpace M] [T2Space M]
variable (P : LeafProduct G) (q : M)

theorem inc_eq (u : P.X) (v : EuclideanSpace ℝ (Fin P.d)) :
    P.inc (P.leaf q u) v = mfderiv (𝓡 P.d) (𝓡 n) (P.leaf q) u v := by
  let I := (𝓡 P.d).prod (𝓡 P.l)
  have he : P.e.symm ∘ (P.leaf q) = fun y => (y,(P.e.symm q).2) :=
    funext fun y => P.e.symm_apply_apply (y,(P.e.symm q).2)
  have h := mfderiv_comp_apply u (P.e.symm.contMDiff.mdifferentiableAt (by simp))
    ((P.leaf_smooth q).mdifferentiableAt (by simp)) v
  apply (P.splitT (P.leaf q u)).injective
  rw [P.splitT_inc,P.splitT_apply,← h,he,mfderiv_prod_left]
  rfl

theorem inc_base (v : EuclideanSpace ℝ (Fin P.d)) :
    P.inc q v = (show EuclideanSpace ℝ (Fin n) from
      mfderiv (𝓡 P.d) (𝓡 n) (P.leaf q) (P.e.symm q).1 v) := by
  have h := P.inc_eq q (P.e.symm q).1 v
  change (show EuclideanSpace ℝ (Fin n) from P.inc (P.leaf q (P.e.symm q).1) v) = _ at h
  rw [P.leaf_self] at h
  exact h

end LeafProduct

omit [SigmaCompactSpace M] [T2Space M] in
theorem MarkedFactors.inc_complex {m : ℕ} (D : MarkedFactors G J m) (i : Fin D.count)
    (x : M) (v : TangentSpace (𝓡 (D.B i).d) ((D.B i).e.symm x).1) :
    (D.B i).inc x (D.K i _ v) = J x ((D.B i).inc x v) := by
  rw [(D.B i).inc_base,(D.B i).inc_base]
  have h := D.holomorphic i x ((D.B i).e.symm x).1 v
  rw [(D.B i).leaf_self] at h
  exact h

end Paper
end AncientKRF
end

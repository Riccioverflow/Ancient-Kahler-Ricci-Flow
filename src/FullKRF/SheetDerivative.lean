import FullKRF.LeafTransition

/-! # Differentiating the transition and its projection along the entire leaf -/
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

open PointedFactor CurvatureTrace Rigidity
open DifferentialGeometry.Geometry.Curvature.Bounds
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace Overlap
variable {n m : ℕ} {κ ε : ℝ}
namespace Interior
variable {p : Interior.{u} n m κ ε} {i : Fin p.P.P.count} {j : Fin p.Q.P.count}
    {δ a r : ℝ}
namespace Sheet
variable (D : Sheet p i)

variable (u : (p.P.P.B i).X) (v : Space (p.P.P.B i).d)

theorem source_deriv :
    (D.point u).src.tangent (mfderiv (𝓡 (p.P.P.B i).d) (𝓡 n) D.S.map u v) =
    (p.P.P.B i).inc (D.point u).src.model.p v := by
  have hx : D.S.map u ∈ p.P.D.C.ambient.source := D.S.in_chart u
  have h := mfderiv_comp_apply u (p.P.D.C.ambient.mdifferentiableAt (by simp) hx)
    (D.S.smooth.mdifferentiableAt (by simp)) v
  have he : p.P.D.C.ambient ∘ D.S.map = ⇑((p.P.P.B i).leaf p.src.model.p) := by
    funext y
    exact (p.P.D.C.ambient_apply ⟨D.S.map y,D.S.in_chart y⟩).trans (D.src_point y)
  change (p.P.D.T ⟨D.S.map u,D.S.in_chart u⟩ _) = _
  rw [ModelChart.T_apply,← p.P.D.C.ambient_deriv,D.src_point,(p.P.P.B i).inc_eq]
  rw [he] at h
  exact h.symm

theorem deriv :
    (D.point u).along i v = mfderiv (𝓡 (p.P.P.B i).d) (𝓡 n) D.map u v := by
  have hx : D.S.map u ∈ p.Q.D.C.ambient.source := D.domain u
  have h := mfderiv_comp_apply u (p.Q.D.C.ambient.mdifferentiableAt (by simp) hx)
    (D.S.smooth.mdifferentiableAt (by simp)) v
  change (D.point u).tgt.tangent ((D.point u).src.tangent.symm
    ((p.P.P.B i).inc (D.point u).src.model.p v)) = _
  rw [← D.source_deriv,(D.point u).src.tangent.symm_apply_apply]
  exact ((p.Q.D.T_apply ⟨_,D.domain u⟩ _).trans
    (p.Q.D.C.ambient_deriv ⟨_,D.domain u⟩ _).symm).trans h.symm

theorem projected_deriv (j : Fin p.Q.P.count) :
    (D.point u).projected i j v =
      mfderiv (𝓡 (p.P.P.B i).d) (𝓡 (p.Q.P.B j).d) (D.toFactor j) u v := by
  change (p.Q.P.B j).pr (D.point u).tgt.model.p ((D.point u).along i v) = _
  rw [← D.at_target,D.deriv,toFactor,mfderiv_comp_apply u
    ((p.Q.P.proj_smooth j).mdifferentiableAt (by simp)) (D.smooth.mdifferentiableAt (by simp)),
    p.Q.P.deriv_proj]

end Sheet
end Interior
end Overlap

end Paper
end AncientKRF
end

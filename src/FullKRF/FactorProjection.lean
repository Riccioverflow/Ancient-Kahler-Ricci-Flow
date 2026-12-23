import FullKRF.FactorAtScale

/-! # A nonzero complex projection identifies both limiting scales and the normalized factor types -/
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

variable {n : ℕ} {κ b t : ℝ}

open CurvatureTrace Rigidity
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace PointedFactor


variable {s : ℝ} {k : ℕ} {A : PointedFactor.{u} n κ} {D : PointedFactor.{u} k b}

theorem identification_of_projection (d : (A.atScale s).Projection (D.atScale t))
    (hs : s ≠ 0) (hf : d.f ≠ 0) (hj : ∀ x, d.f (A.complex x) = D.complex (d.f x)) :
    s = t ∧ ∃ U : A.Identification D, U.L.toLinearMap = d.f := by
  let : NeZero n := A.nz
  have hn : (A.atScale s).scalar ≠ 0 := by rwa [atScale_scalar]
  have he := d.scalar_eq hn hf
  rw [atScale_scalar,atScale_scalar] at he
  have hc (x y z : Space n) :
      d.f (A.curv x y z) = D.curv (d.f x) (d.f y) (d.f z) := by
    have hh := d.identity.inputs x y z
    rw [atScale_R,atScale_R] at hh
    simp only [LinearMap.smul_apply,map_smul] at hh
    replace hh := hh.trans (congrArg (fun a : ℝ => a • D.curv (d.f x) (d.f y) (d.f z)) he.symm)
    exact smul_right_injective (Space k) hs hh
  exact ⟨he,⟨d.equiv hn hf,d.metric hn hf,hc,hj⟩,rfl⟩

namespace Identification

def symm (U : A.Identification D) : D.Identification A where
  L := U.L.symm
  metric x y := by rw [← U.metric,U.L.apply_symm_apply,U.L.apply_symm_apply]
  curvature x y z := by
    apply U.L.injective
    rw [U.L.apply_symm_apply,U.curvature,U.L.apply_symm_apply,U.L.apply_symm_apply,
      U.L.apply_symm_apply]
  hol x := by
    apply U.L.injective
    rw [U.L.apply_symm_apply,U.hol,U.L.apply_symm_apply]

def trans {l : ℕ} {B : PointedFactor.{u} l s}
    (U : A.Identification D) (V : D.Identification B) : A.Identification B where
  L := U.L.trans V.L
  metric x y := (V.metric (U.L x) (U.L y)).trans (U.metric _ _)
  curvature x y z := (congrArg V.L (U.curvature x y z)).trans (V.curvature _ _ _)
  hol x := (congrArg V.L (U.hol x)).trans (V.hol _)

end Identification
end PointedFactor

end Paper
end AncientKRF
end

import KRFSphere.LeviMetric
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Sections

/-! # Exterior derivative of the pairing of a covariant derivative with a field -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.DifferentialForm (ofCotangent exteriorDerivative exteriorDerivative_ofCotangent_apply)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

namespace AncientKRF.Factor
set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M}
  {J : TangentJ I M}

theorem pairing_derivative (g : SmoothRiemannianMetric I M)
    {θ : ∀ x : M, TangentSpace I x →L[ℝ] ℝ}
    (hθ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun x : M => TotalSpace.mk' (E →L[ℝ] ℝ) x (θ x)))
    {Y Z : ∀ x : M, TangentSpace I x}
    (hY : ContMDiff I I.tangent ∞ (T% Y)) (hZ : ContMDiff I I.tangent ∞ (T% Z))
    (he : ∀ x v, θ x v = g.inner x ((leviCivitaConnection g).toFun Y x v) (Z x))
    (x : M) (v w : TangentSpace I x) :
    let cov := leviCivitaConnection g
    exteriorDerivative (ofCotangent θ hθ) x ![v,w] =
      g.inner x (riemannOp cov x v w (Y x)) (Z x) +
      g.inner x (cov.toFun Y x w) (cov.toFun Z x v) -
      g.inner x (cov.toFun Y x v) (cov.toFun Z x w) := by
  let cov := leviCivitaConnection g
  have hθ' : MDiffAtCotangent θ x := (hθ x).mdifferentiableAt (by simp)
  have hpair {W : ∀ p : M, TangentSpace I p}
      (hW : ContMDiff I I.tangent ∞ (T% W)) (a : TangentSpace I x) :
      (cotangentCov cov).toFun θ x a (W x) + θ x (cov.toFun W x a) =
        g.inner x (cov.toFun (covApply cov W Y) x a) (Z x) +
        g.inner x (cov.toFun Y x (W x)) (cov.toFun Z x a) := by
    have h₁ := cotangentCov_dualPairing cov hθ' ((hW x).mdifferentiableAt (by simp)) a
    have h₂ := (leviCivitaConnection_isMetricCompatible g).apply
      (((covApply_contMDiff cov hW hY) x).mdifferentiableAt (by simp))
      ((hZ x).mdifferentiableAt (by simp)) a
    rw [show (fun b => θ b (W b)) =
        (fun b => g.inner b (covApply cov W Y b) (Z b)) from funext fun b => he b _] at h₁
    exact h₁.symm.trans h₂
  obtain ⟨V,rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x v
  obtain ⟨W,rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x w
  change exteriorDerivative (ofCotangent θ hθ) x ![V x,W x] =
    g.inner x (riemannOp cov x (V x) (W x) (Y x)) (Z x) +
      g.inner x (cov.toFun Y x (W x)) (cov.toFun Z x (V x)) -
      g.inner x (cov.toFun Y x (V x)) (cov.toFun Z x (W x))
  rw [exteriorDerivative_ofCotangent_apply cov,
    cov.torsion_apply ((V.contMDiff x).mdifferentiableAt (by simp))
      ((W.contMDiff x).mdifferentiableAt (by simp)),map_sub,map_sub,
    riemannOp_apply_smooth cov V.contMDiff W.contMDiff hY,riemannSec_def,map_sub,map_sub,
    sub_apply,sub_apply,he x (VectorField.mlieBracket I V W x)]
  linarith only [hpair W.contMDiff (V x),hpair V.contMDiff (W x)]

end AncientKRF.Factor
end

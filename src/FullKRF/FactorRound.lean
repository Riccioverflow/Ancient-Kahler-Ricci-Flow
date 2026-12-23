import FullKRF.ModelScalar
import FullKRF.RealRound
import FullKRF.FactorIsometry
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SimplyConnectedSpaceForm
import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
import DifferentialGeometry.Geometry.Curvature.DimensionTwo.RicciScalar

/-! # Compact Einstein factors in dimensions at most three -/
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
universe u v
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false


namespace RealFactor
variable {k m j l : ℕ} (A : RealFactor.{u} k) (B : RealFactor.{v} j)

local instance factorRank (k : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k+1))) = k+1) :=
  ⟨finrank_euclideanSpace_fin⟩

theorem sectional_low (h₂ : 2 ≤ k) (h₃ : k ≤ 3) (x : A.X) (v w : TangentSpace (𝓡 k) x) :
    metricRm04StandardAt A.g x v w w v = (roundSphereShrinkerRadius k ^ 2)⁻¹ *
      (A.g.inner x v v * A.g.inner x w w - A.g.inner x v w * A.g.inner x v w) := by
  rw [roundSphereShrinkerRadius_sq h₂]
  rcases (show k = 2 ∨ k = 3 by omega) with hk | hk
  · have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = 2 := by
      rw [finrank_euclideanSpace_fin,hk]
    rw [metricRm04StdAt_eq_scalar_div_two_of_finrank_eq_two A.g hd,A.scalar,
      A.g.symm x w v]
    norm_num [show (k:ℝ) = 2 by exact_mod_cast hk]
  have hd : Module.finrank ℝ (TangentSpace (𝓡 k) x) = 3 :=
    finrank_euclideanSpace_fin.trans hk
  have he (u z : TangentSpace (𝓡 k) x) :
      metricRicciAt A.g x (vec2 u z) = (metricScalarAt A.g x / 3)*A.g.inner x u z := by
    rw [metricRicciAt_apply_eq_ricciTensor,A.einstein,A.scalar]
    norm_num [show (k:ℝ) = 3 by exact_mod_cast hk]
  rw [metricRm04StdAt_eq_scalar_div_six_of_finrank_eq_three_of_einstein A.g x hd he,A.scalar]
  norm_num [show (k:ℝ) = 3 by exact_mod_cast hk]

theorem round_low (h₂ : 2 ≤ k) (h₃ : k ≤ 3) :
    ∃ e : A.X ≃ₘ⟮𝓡 k,𝓡 k⟯ UnitSphere k,
      pullbackMetricCross
        (roundSphereShrinkerMetric (A := EuclideanSpace ℝ (Fin (k+1))) h₂) e = A.g := by
  have hp := sq_pos_of_pos (roundSphereShrinkerRadius_pos h₂)
  obtain ⟨e,he⟩ := exists_isometry_round_sphere_of_constant_positive_sectional_curvature
    (show 1 < k from h₂) finrank_euclideanSpace_fin A.g _ (inv_pos.mpr hp)
      (A.sectional_low h₂ h₃)
  refine ⟨e,?_⟩
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [pullbackMetricCross_inner,roundSphereShrinkerMetric,scaleMetric_inner,he,
    mul_inv_cancel_left₀ hp.ne']

theorem isometric_low (D : RealFactor.{v} k) (h₃ : k ≤ 3) : A.Isometric D := by
  rcases A.dim with hz | h₂
  · let : Subsingleton A.X := singleton_of_dim_zero hz
    let : Subsingleton D.X := singleton_of_dim_zero hz
    obtain ⟨x⟩ := (inferInstance : Nonempty A.X)
    obtain ⟨y⟩ := (inferInstance : Nonempty D.X)
    refine ⟨⟨fun _ => y,fun _ => x,fun _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _⟩,?_⟩
    intro z w
    rw [Subsingleton.elim z w,riemannianEDistOf_self,riemannianEDistOf_self]
  obtain ⟨e,he⟩ := A.round_low h₂ h₃
  obtain ⟨f,hf⟩ := D.round_low h₂ h₃
  refine ⟨e.toEquiv.trans f.toEquiv.symm,fun x y => ?_⟩
  change riemannianEDistOf D.g (f.symm (e x)) (f.symm (e y)) = _
  rw [← he,← hf,riemannianEDistOf_pullbackMetricCross,riemannianEDistOf_pullbackMetricCross,
    f.apply_symm_apply,f.apply_symm_apply]

end RealFactor

end Paper
end AncientKRF
end

import KRFExperiment.SurfaceNorm
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Shape
import DifferentialGeometry.Geometry.Curvature.Riemann.Basic.Sections
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling

/-!
# Positive curvature test on the genuine round two-sphere
The quarter-turn is chosen on each tangent space, independently of other
points. The argument tests the metric, sign, norm and scaling on a nonflat
surface. It makes no assertion about global orientation or complex atlases.
-/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace AncientKRF.RoundTest
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
local notation "g₀" => roundMetric (E := E3) (n := 2)

theorem unit_geometry (x : S2) : SurfaceCurvatureAt (I := 𝓡 2) g₀ x 1 := by
  intro u v z w
  obtain ⟨U,hu⟩ := ContMDiffSection.exists_eq_at (I := 𝓡 2)
    (F := EuclideanSpace ℝ (Fin 2)) (V := (TangentSpace (𝓡 2) : S2 → Type _))
    (n := (⊤ : ℕ∞)) x u
  obtain ⟨V,hv⟩ := ContMDiffSection.exists_eq_at (I := 𝓡 2)
    (F := EuclideanSpace ℝ (Fin 2)) (V := (TangentSpace (𝓡 2) : S2 → Type _))
    (n := (⊤ : ℕ∞)) x v
  obtain ⟨Z,hz⟩ := ContMDiffSection.exists_eq_at (I := 𝓡 2)
    (F := EuclideanSpace ℝ (Fin 2)) (V := (TangentSpace (𝓡 2) : S2 → Type _))
    (n := (⊤ : ℕ∞)) x z
  obtain ⟨W,hw⟩ := ContMDiffSection.exists_eq_at (I := 𝓡 2)
    (F := EuclideanSpace ℝ (Fin 2)) (V := (TangentSpace (𝓡 2) : S2 → Type _))
    (n := (⊤ : ℕ∞)) x w
  subst u; subst v; subst z; subst w
  have r : metricRm04StandardAt g₀ x (U x) (V x) (Z x) (W x) =
      (g₀).inner x (W x) (connectionRiemannCurvatureField (metricCov g₀) U V Z x) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At_apply_smooth g₀ (metricCov g₀) (metricCov_smooth g₀) U V Z W x
  rw [paperRm, r, roundMetric_inner, real_inner_comm,
    dIncl_curv_inner Z U V x (W x) (ambDeriv_section_mdiffAt Z V x) (ambDeriv_section_mdiffAt Z U x)]
  simp only [roundMetric_inner, roundInner_apply]
  rw [real_inner_comm (dIncl (n := 2) x (Z x)) (dIncl (n := 2) x (V x)),
    real_inner_comm (dIncl (n := 2) x (Z x)) (dIncl (n := 2) x (U x))]
  ring

theorem scaled_geometry (c : ℝ) (hc : 0 < c) (x : S2) :
    SurfaceCurvatureAt (I := 𝓡 2) (scaleMetric c hc g₀) x c⁻¹ := by
  intro u v z w
  have h := unit_geometry x u v z w
  unfold paperRm at h ⊢
  rw [metricRmStandard_scale, ← mul_neg, h]
  simp only [scaleMetric_inner]
  field_simp

theorem scaled_round_test (c : ℝ) (hc : 0 < c) (x : S2) :
    let g := scaleMetric c hc g₀
    ∃ L : TangentSpace (𝓡 2) x →ₗ[ℝ] TangentSpace (𝓡 2) x,
      (∀ u, L (L u) = -u) ∧ (∀ u v, g.inner x (L u) (L v) = g.inner x u v) ∧
      ComplexBK (paperRm g x) L ∧
      metricScalarAt g x = 2 / c ∧ rmNorm g x = 2 / c ∧
      0 < metricScalarAt g x ∧ rmNorm g x ≤ 8 * metricScalarAt g x := by
  have d : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have h := scaled_geometry c hc x
  have hp := inv_pos.mpr hc
  obtain ⟨L,sq,orth,bk,est⟩ := surface_sign d h
  obtain ⟨r,norm⟩ := surface_norm d h
  rw [abs_of_pos hp] at norm
  refine ⟨L,sq,orth,bk.mpr hp.le,?_,?_,?_,(est hp.le).2⟩
  · exact r.trans (div_eq_mul_inv _ _).symm
  · exact norm.trans (div_eq_mul_inv _ _).symm
  · rw [r]
    positivity

end AncientKRF.RoundTest
end

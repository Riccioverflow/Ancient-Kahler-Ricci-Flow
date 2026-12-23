import FullKRF.LeafDifferential
import FullKRF.PowerIntegral
import DifferentialGeometry.Geometry.Curvature.CurvatureRicciContraction

/-! # The scalar-one metric and volume of an Einstein leaf -/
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

namespace LeafProduct
omit [SigmaCompactSpace M] [T2Space M]
variable {B : LeafProduct G} {m l : ℕ} {R : ℝ}

theorem Einstein.scalar (h : B.Einstein m R) (x : B.X) : metricScalarAt B.g x = R := by
  let T := EuclideanSpace ℝ (Fin B.d)
  let b := smoothOrthoFrameBasis B.g x
  have ho (i j : Fin (Module.finrank ℝ T)) :
      B.g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin B.d))) :=
      ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    unfold b
    rw [smoothOrthoFrameBasis_apply,smoothOrthoFrameBasis_apply]
    exact smoothOrthoFrame_orthonormal_at_center B.g x i j
  have hd : 0 < (B.d:ℝ) := by exact_mod_cast (show 0 < B.d from lt_of_lt_of_le (by decide) h.lower)
  rw [metricScalarAt_eq_sum_ricciTensor_orthonormal B.g b ho]
  simp only [h.equation,ho,ite_true,mul_one,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,finrank_euclideanSpace_fin]
  field_simp

theorem Einstein.normalized (h : B.Einstein m R) (hR : 0 < R) (x : B.X) :
    metricScalarAt (scaleMetric R hR B.g) x = 1 := by
  rw [metricScalarAt_scaleMetric,h.scalar,inv_mul_cancel₀ hR.ne']

/-- Volume of the homothetic scalar-one representative. -/
def modelVolume (B : LeafProduct G) (R : ℝ) (hR : 0 < R) : ℝ :=
  FormPower.vol (scaleMetric R hR B.g)

theorem volume (B : LeafProduct G) (hd : 2*l = B.d) (hR : 0 < R) :
    FormPower.vol B.g = B.modelVolume R hR * (R^l)⁻¹ :=
  FormPower.vol_normalization B.g hd R hR

end LeafProduct

end Paper
end AncientKRF
end

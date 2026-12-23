import DifferentialGeometry.Analysis.Integration.Measure.ModelHaar
import KRFRank.RadialBall
import KRFRank.MassObstruction

/-! # Exact Euclidean normalization of the isolated-point formula -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton.Localization
open EntropyRigidity TwoPlanes

variable {n : ℕ}
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "Iₙ" => 𝓡 n

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric (𝓡 n) M} {J : TangentJ (𝓡 n) M}
  {f : C^∞⟮𝓡 n,M;ℝ⟯} {p : M} {d : Fin n → ℝ}
  {e : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) p)}

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {D : PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞}

open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Analysis.Integration.Measure
open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure Iₙ M
variable {φ : ℝ → ℝ}

attribute [local instance] euMeas euBorel
local notation "μₙ" => Chart.modelHaar (E := Eu)
variable {m : ℕ}

theorem factor_density :
    (Measure.addHaarScalarFactor μₙ volume : ℝ) * modelDensity n = 1 := by
  let B : LinearMap.BilinForm ℝ Eu := innerₗ Eu
  have he := modelHaarScalarFactor_mul_sqrt_det_toMatrix B (EuclideanSpace.basisFun (Fin n) ℝ)
  have ht : LinearMap.BilinForm.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis B = 1 := by
    ext i j
    rw [Matrix.one_apply,LinearMap.BilinForm.toMatrix_apply]
    exact standard_inner i j
  rw [ht,Matrix.det_one,Real.sqrt_one] at he
  have hB : LinearMap.BilinForm.toMatrix (chartModelBasis Eu) B =
      Matrix.of (fun i j => inner ℝ (chartModelBasis Eu i) (chartModelBasis Eu j)) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  rw [hB] at he
  exact he

theorem mass_value (hn : n = 2*m) (hm : 0 < m) :
    mass n m = Real.pi^m / m.factorial := by
  let : NeZero n := ⟨by omega⟩
  let b := stdOrthonormalBasis ℝ Eu
  have hd := factor_density (n := n)
  rw [modelHaar_addHaarScalarFactor_eq_abs_det b] at hd
  have hr : Module.finrank ℝ Eu = n := finrank_euclideanSpace_fin
  rw [mass,radial_ball μₙ (hr.trans hn) hm,Measure.real,modelHaar_eq_det_smul_volume b,
    smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),
    mul_right_comm,hd,one_mul,InnerProductSpace.volume_ball_of_dim_even (hr.trans hn),
    ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_ofReal (by positivity)]

end AncientKRF.Soliton.Localization
end

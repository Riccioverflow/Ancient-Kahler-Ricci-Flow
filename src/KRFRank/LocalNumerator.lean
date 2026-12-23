import KRFRank.GradientDensity
import KRFRank.SolitonLocalization
import KRFRank.RadialKernel

/-! # The continuous factor remaining after extraction of the radial kernel -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open EntropyRigidity TwoPlanes

local notation "Eu" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓡 4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {J : TangentJ (𝓡 4) M}
  {f : C^∞⟮𝓡 4,M;ℝ⟯} {p : M} {a b : ℝ}
  {e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)}

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {D : PartialDiffeomorph (𝓡 4) (𝓡 4) (EuclideanSpace ℝ (Fin 4)) M ∞}

open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Analysis.Integration.Measure
open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I₄ M
variable {φ : ℝ → ℝ}

def numerator (φ : ℝ → ℝ) (ε : ℝ) (g : SmoothRiemannianMetric I₄ M)
    (f : M → ℝ) (x : M) : ℝ :=
  let w := f x - metricScalarAt g x + ε
  deriv (deriv φ) (f x) * w^2 - deriv φ (f x) * (2 - metricScalarAt g x) * w +
    φ (f x) * hessianProduct g x

theorem numerator_cont (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄,M;ℝ⟯)
    (hφ : ContDiff ℝ ∞ φ) :
    Continuous (fun q : ℝ × M => numerator φ q.1 g f q.2) := by
  have hf : Continuous (fun q : ℝ × M => f q.2) := f.contMDiff.continuous.comp continuous_snd
  have hr : Continuous (fun q : ℝ × M => metricScalarAt g q.2) :=
    (metricScalar_smooth g).continuous.comp continuous_snd
  have hz : Continuous (fun q : ℝ × M => hessianProduct g q.2) :=
    (continuous_const.sub (continuous_const.mul hr)).add
      ((density_continuous g).comp continuous_snd)
  have hw := (hf.sub hr).add continuous_fst
  have h₁ := (contDiff_infty_iff_deriv.mp hφ).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  exact (((h₂.continuous.comp hf).mul (hw.pow 2)).sub
    (((h₁.continuous.comp hf).mul (continuous_const.sub hr)).mul hw)).add
      ((hφ.continuous.comp hf).mul hz)

theorem numerator_zero (hw : WeightFrame g p e a b)
    (hn : hamiltonNormalized g f 1) (hp : gradFun g f p = 0) (φ : ℝ → ℝ) :
    numerator φ 0 g f p = φ (f p) * (8 * a * b) := by
  have he := hn p
  rw [hp,map_zero,add_zero,one_mul] at he
  simp [numerator,hessianProduct_eq hw,he]

omit [T2Space M] in
theorem localTerm_radial (hn : hamiltonNormalized g f 1) (φ : ℝ → ℝ) {ε : ℝ}
    (hε : 0 < ε) {x : M} {z : Eu} (hx : gradSq g f x = ‖z‖^2) :
    localTerm φ ε g f x = radial ε z * numerator φ ε g f x := by
  have he := hn x
  change metricScalarAt g x + gradSq g f x = 1 * f x at he
  have hz : f x - metricScalarAt g x = ‖z‖^2 := by linarith only [he,hx]
  dsimp only [localTerm,numerator,pole,radial]
  rw [hz]
  have h : ‖z‖^2 + ε ≠ 0 := by positivity
  field_simp

end AncientKRF.Soliton
end

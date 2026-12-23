import KRFRank.RateMap
import DifferentialGeometry.Analysis.Integration.Measure.ParamDensityComposition
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean

/-! # Volume density in gradient coordinates at the center -/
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

/-- Conversion factor from the fixed coordinate measure on the model to Euclidean volume. -/
def modelDensity : ℝ :=
  Real.sqrt (Matrix.det (Matrix.of fun i j => inner ℝ (chartModelBasis Eu i) (chartModelBasis Eu j)))

theorem GradientChart.rescaled_inner (hc : GradientChart g f p e a b D)
    (hw : WeightFrame g p e a b) (v w : Eu) :
    let Φ := (D : Eu → M) ∘ (rateMap a b : Eu → Eu)
    g.inner (Φ 0) (mfderiv I₄ I₄ Φ 0 v) (mfderiv I₄ I₄ Φ 0 w) = inner ℝ v w := by
  let R := rateMap a b
  have he : R 0 = 0 := map_zero _
  let Φ := (D : Eu → M) ∘ R
  have hx : Φ 0 = p := (congrArg D he).trans hc.center
  have hd : MDifferentiableAt I₄ I₄ D (R 0) := by
    rw [he]
    exact (D.contMDiffOn_toFun.contMDiffAt
      (D.open_source.mem_nhds hc.zero)).mdifferentiableAt (by simp)
  let L : Eu →L[ℝ] Eu := mfderiv I₄ I₄ Φ 0
  have hL (i : Fin 4) : L (standard i) = (e i : Eu) := by
    have hk := mfderiv_comp 0 hd (R.differentiable.mdifferentiable _)
    rw [mfderiv_eq_fderiv,R.fderiv] at hk
    let B (y : Eu) : Eu →L[ℝ] Eu := mfderiv I₄ I₄ D y
    have hj : L (standard i) = B (R 0) (R (standard i)) :=
      congrArg (fun A => A (standard i)) hk
    rw [hj,he,show R (standard i) = _ from rateMap_apply a b i,standard_apply]
    exact hc.deriv i
  let G (x : M) (y z : Eu) := g.inner x y z
  change G (Φ 0) (L v) (L w) = _
  rw [hx]
  exact standard_isometry L hw hL v w

theorem GradientChart.density (hc : GradientChart g f p e a b D)
    (hw : WeightFrame g p e a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    paramDensity g D 0 = modelDensity / (a^2 * b^2) := by
  have hm : MDifferentiableAt I₄ I₄ D (rateMap a b 0) := by
    rw [map_zero]
    exact (D.contMDiffOn_toFun.contMDiffAt
      (D.open_source.mem_nhds hc.zero)).mdifferentiableAt (by simp)
  have he := paramDensity_comp g hm (rateMap a b).differentiableAt
  rw [(rateMap a b).fderiv,rateMap_det,abs_of_nonneg (by positivity),map_zero] at he
  apply (eq_div_iff (by positivity : a^2 * b^2 ≠ 0)).mpr
  rw [mul_comm,← he,paramDensity_apply]
  unfold modelDensity
  congr 2
  ext i j
  exact hc.rescaled_inner hw _ _

end AncientKRF.Soliton
end

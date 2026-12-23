import KRFRank.LocalizationChart
import KRFRank.NewtonDeterminant
import KRFRank.EvenLimit

/-! # The Euclidean endomorphism with the two angular speeds as double eigenvalues -/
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

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {D : PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞}

def standard : Module.Basis (Fin n) ℝ Eu := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

theorem standard_apply (i : Fin n) : standard i = EuclideanSpace.single i (1:ℝ) :=
  by simp [standard]

theorem standard_inner (i j : Fin n) :
    inner ℝ (standard i) (standard j) = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal i j

def rateMap (d : Fin n → ℝ) : Eu →L[ℝ] Eu :=
  (Matrix.toLin standard standard (Matrix.diagonal d)).toContinuousLinearMap

theorem rateMap_apply (d : Fin n → ℝ) (i : Fin n) :
    rateMap d (standard i) = d i • standard i := by
  change Matrix.toLin standard standard (Matrix.diagonal d) (standard i) = _
  rw [Matrix.toLin_self]
  simp [Matrix.diagonal_apply,ite_smul]

theorem rateMap_det (d : Fin n → ℝ) : (rateMap d).det = ∏ i, d i := by
  change LinearMap.det (Matrix.toLin standard standard (Matrix.diagonal d)) = _
  rw [LinearMap.det_toLin,Matrix.det_diagonal]

omit [T2Space M] in
theorem standard_isometry (L : Eu →L[ℝ] Eu) (hw : ∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0)
    (h : ∀ i, L (standard i) = (e i : Eu)) (v w : Eu) :
    g.inner p (L v) (L w) = inner ℝ v w := by
  have he (i : Fin n) (w : Eu) : g.inner p (L (standard i)) (L w) = inner ℝ (standard i) w := by
    rw [← (standard (n := n)).sum_repr w]
    simp only [map_sum,map_smul,smul_eq_mul,h,hw,inner_sum,real_inner_smul_right,standard_inner]
  rw [← (standard (n := n)).sum_repr v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,
    sum_inner,real_inner_smul_left,he]


open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Analysis.Integration.Measure
open DifferentialGeometry.Analysis.Integration.Measure.Parametric

/-- Conversion factor from the fixed coordinate measure on the model to Euclidean volume. -/
def modelDensity (k : ℕ) : ℝ :=
  Real.sqrt (Matrix.det (Matrix.of fun i j => inner ℝ (chartModelBasis (EuclideanSpace ℝ (Fin k)) i) (chartModelBasis (EuclideanSpace ℝ (Fin k)) j)))

omit [T2Space M] in
theorem GradientChart.rescaled_inner (hc : GradientChart g f p e d D)
    (hw : ∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0) (v w : Eu) :
    let Φ := (D : Eu → M) ∘ (rateMap d : Eu → Eu)
    g.inner (Φ 0) (mfderiv Iₙ Iₙ Φ 0 v) (mfderiv Iₙ Iₙ Φ 0 w) = inner ℝ v w := by
  let R := rateMap d
  have he : R 0 = 0 := map_zero _
  let Φ := (D : Eu → M) ∘ R
  have hx : Φ 0 = p := (congrArg D he).trans hc.center
  have hd : MDifferentiableAt Iₙ Iₙ D (R 0) := by
    rw [he]
    exact (D.contMDiffOn_toFun.contMDiffAt
      (D.open_source.mem_nhds hc.zero)).mdifferentiableAt (by simp)
  let L : Eu →L[ℝ] Eu := mfderiv Iₙ Iₙ Φ 0
  have hL (i : Fin n) : L (standard i) = (e i : Eu) := by
    have hk := mfderiv_comp 0 hd (R.differentiable.mdifferentiable _)
    rw [mfderiv_eq_fderiv,R.fderiv] at hk
    let B (y : Eu) : Eu →L[ℝ] Eu := mfderiv Iₙ Iₙ D y
    have hj : L (standard i) = B (R 0) (R (standard i)) :=
      congrArg (fun A => A (standard i)) hk
    rw [hj,he,show R (standard i) = _ from rateMap_apply d i,standard_apply]
    exact hc.deriv i
  let G (x : M) (y z : Eu) := g.inner x y z
  change G (Φ 0) (L v) (L w) = _
  rw [hx]
  exact standard_isometry L hw hL v w

omit [T2Space M] in
theorem GradientChart.density (hc : GradientChart g f p e d D)
    (hw : ∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0) (hn : (∏ i, d i) ≠ 0) :
    paramDensity g D 0 = modelDensity n / |∏ i, d i| := by
  have hm : MDifferentiableAt Iₙ Iₙ D (rateMap d 0) := by
    rw [map_zero]
    exact (D.contMDiffOn_toFun.contMDiffAt
      (D.open_source.mem_nhds hc.zero)).mdifferentiableAt (by simp)
  have he := paramDensity_comp g hm (rateMap d).differentiableAt
  rw [(rateMap d).fderiv,rateMap_det,map_zero] at he
  apply (eq_div_iff (abs_ne_zero.mpr hn)).mpr
  rw [mul_comm,← he,paramDensity_apply]
  unfold modelDensity
  congr 2
  ext i j
  exact hc.rescaled_inner hw _ _

end AncientKRF.Soliton.Localization
end

import KRFRank.LocalNumerator
import KRFRank.RadialLimit
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Integration
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! # The rescaled integral in an isolated critical chart -/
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

set_option maxHeartbeats 450000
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

local instance euMeas : MeasurableSpace Eu := borel Eu
local instance euBorel : BorelSpace Eu := ⟨rfl⟩
local notation "μ₄" => Chart.modelHaar (E := Eu)

def residueMass : ℝ := radialMass μ₄ * modelDensity * 8

theorem residueMass_pos : 0 < residueMass := by
  have hd : 0 < modelDensity :=
    Real.sqrt_pos.mpr (Matrix.posDef_gram_of_linearIndependent
      (chartModelBasis Eu).linearIndependent).det_pos
  exact mul_pos (mul_pos (radialMass_pos μ₄ finrank_euclideanSpace_fin) hd) (by norm_num)

def chartFactor (g : SmoothRiemannianMetric I₄ M) (f : M → ℝ)
    (D : PartialDiffeomorph I₄ I₄ Eu M ∞) (φ : ℝ → ℝ) (ε : ℝ) (z : Eu) :=
  paramDensity g D z * numerator φ ε g f (D z)

theorem factor_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {K : Set X}
    {d : X → ℝ} {P : X → Y} {Q : ℝ → Y → ℝ}
    (hd : ContinuousOn d K) (hP : ContinuousOn P K)
    (hQ : Continuous (fun q : ℝ × Y => Q q.1 q.2)) :
    ContinuousOn (fun q : ℝ × X => d q.2 * Q q.1 (P q.2)) (Icc 0 1 ×ˢ K) := by
  have hπ : MapsTo (Prod.snd : ℝ × X → X) (Icc 0 1 ×ˢ K) K := fun _ h => h.2
  have hq : ContinuousOn (fun q : ℝ × X => (q.1,P q.2)) (Icc 0 1 ×ˢ K) :=
    continuousOn_fst.prodMk (hP.comp continuousOn_snd hπ)
  exact (hd.comp continuousOn_snd hπ).mul (hQ.comp_continuousOn hq)

theorem factor_cont (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄,M;ℝ⟯)
    (hφ : ContDiff ℝ ∞ φ) {K : Set Eu} (hD : K ⊆ D.source) :
    ContinuousOn (fun q : ℝ × Eu => chartFactor g f D φ q.1 q.2) (Icc 0 1 ×ˢ K) := by
  have hh : ContinuousOn (paramDensity g D) K :=
    (continuousOn_paramDensity g (f := (D : Eu → M)) D.open_source
      (D.contMDiffOn_toFun.of_le (by simp))).mono hD
  exact factor_comp (d := paramDensity g D) (P := (D : Eu → M))
    (Q := fun t => numerator φ t g f) hh (D.contMDiffOn_toFun.continuousOn.mono hD)
    (numerator_cont g f hφ)

theorem GradientChart.factor_zero (hc : GradientChart g f p e a b D)
    (hw : WeightFrame g p e a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (hn : hamiltonNormalized g f 1) (hp : gradFun g f p = 0) (φ : ℝ → ℝ) :
    radialMass μ₄ * chartFactor g f D φ 0 0 = residueMass * (φ (f p)/(a*b)) := by
  unfold chartFactor residueMass
  rw [hc.center,numerator_zero hw hn hp,hc.density hw ha hb]
  field_simp

theorem GradientChart.limit (hc : GradientChart g f p e a b D)
    (hw : WeightFrame g p e a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (hn : hamiltonNormalized g f 1) (hp : gradFun g f p = 0) (hφ : ContDiff ℝ ∞ φ)
    {K s : Set Eu} (hK : IsCompact K) (hsub : s ⊆ K) (hD : K ⊆ D.source)
    (hs : MeasurableSet s) (h₀ : s ∈ 𝓝 (0:Eu)) :
    Tendsto (fun ε => ∫ z in s, radial ε z *
      (paramDensity g D z * numerator φ ε g f (D z)) ∂μ₄)
      (𝓝[>] (0:ℝ)) (𝓝 (residueMass * (φ (f p) / (a * b)))) := by
  rw [← hc.factor_zero hw ha hb hn hp φ]
  exact radial_limit μ₄ finrank_euclideanSpace_fin hK hsub hs h₀
    (F := chartFactor g f D φ) (factor_cont g f hφ hD)

end AncientKRF.Soliton
end

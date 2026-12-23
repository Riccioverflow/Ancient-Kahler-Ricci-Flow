import KRFRank.LocalizationDensity

/-! # Mass at a nondegenerate critical point in any even dimension -/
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

set_option maxHeartbeats 450000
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

local instance euMeas : MeasurableSpace Eu := borel Eu
local instance euBorel : BorelSpace Eu := ⟨rfl⟩
local notation "μₙ" => Chart.modelHaar (E := Eu)


variable {m : ℕ}
local notation "Rk" => Module.finrank ℝ Eu


def mass (k l : ℕ) : ℝ :=
  radialMass (Chart.modelHaar (E := EuclideanSpace ℝ (Fin k))) l * modelDensity k

theorem mass_pos (hm : n = 2*m) : 0 < mass n m := by
  have hd : 0 < modelDensity n :=
    Real.sqrt_pos.mpr (Matrix.posDef_gram_of_linearIndependent
      (chartModelBasis Eu).linearIndependent).det_pos
  exact mul_pos (radialMass_pos μₙ (finrank_euclideanSpace_fin.trans hm)) hd

theorem spectrum_product (hk : IsKahler g J) (hm : n = 2*m) {N : ℕ} (he : N = Rk)
    {u : Module.Basis (Fin N) ℝ (TangentSpace Iₙ p)} {c : Fin N → ℝ}
    (ho : ∀ i j, g.inner p (u i) (u j) = if i = j then 1 else 0)
    (hw : ∀ i, Weight g p (u i) (c i)) :
    (Newton.coeff g p m)^2 = ∏ i, c i := by
  subst N
  exact (Newton.trace_law hw).product_sq (paired_spectrum hk ho hw)
    ((Fintype.card_fin _).trans (finrank_euclideanSpace_fin.trans hm))

theorem GradientChart.limit (hc : GradientChart g f p e d D)
    (ho : ∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0)
    (hw : ∀ i, Weight g p (e i) (d i))
    (hk : IsKahler g J) (hm : n = 2*m) (hd : (∏ i, d i) ≠ 0)
    (hφ : ContDiff ℝ ∞ φ) {K s : Set Eu} (hK : IsCompact K) (hsub : s ⊆ K) (hD : K ⊆ D.source)
    (hs : MeasurableSet s) (h₀ : s ∈ 𝓝 (0:Eu)) :
    Tendsto (fun ε => ∫ z in s, radial m ε z *
      (paramDensity g D z * (φ (f (D z)) * Newton.coeff g (D z) m)) ∂μₙ)
      (𝓝[>] (0:ℝ)) (𝓝 (mass n m * (φ (f p) / Newton.coeff g p m))) := by
  let F (_ : ℝ) (z : Eu) := paramDensity g D z * (φ (f (D z)) * Newton.coeff g (D z) m)
  have hh : ContinuousOn (paramDensity g D) K :=
    (continuousOn_paramDensity g (f := (D : Eu → M)) D.open_source
      (D.contMDiffOn_toFun.of_le (by simp))).mono hD
  have hF : ContinuousOn (fun q : ℝ × Eu => F q.1 q.2) (Icc 0 1 ×ˢ K) :=
    factor_comp (d := paramDensity g D) (P := (D : Eu → M))
      (Q := fun _ y => φ (f y) * Newton.coeff g y m) hh
      (D.contMDiffOn_toFun.continuousOn.mono hD)
      (((hφ.continuous.comp f.contMDiff.continuous).mul (Newton.coeff_cont g m)).comp continuous_snd)
  have he : radialMass μₙ m * F 0 0 = mass n m * (φ (f p) / Newton.coeff g p m) := by
    have hp := spectrum_product hk hm finrank_euclideanSpace_fin.symm ho hw
    have hn : Newton.coeff g p m ≠ 0 := fun hz => hd (by rw [← hp,hz]; norm_num)
    unfold F mass
    rw [hc.center,hc.density ho hd,← hp,abs_of_nonneg (sq_nonneg _)]
    field_simp
  rw [← he]
  exact radial_limit μₙ (finrank_euclideanSpace_fin.trans hm) hK hsub hs h₀ hF

end AncientKRF.Soliton.Localization
end

import KRFRank.CriticalRegion
import KRFRank.LinearScale

/-! # The linear remainder vanishes if the constant remainder does -/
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
variable {σ : ℝ}
open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I₄ M
variable {φ : ℝ → ℝ} {S : Finset M} {V : Set M}
variable [CompactSpace M]

def linearTest (s : ℝ) := s - 2

theorem linearTest_deriv : deriv linearTest = fun _ => 1 :=
  funext fun x => ((hasDerivAt_id' x).sub_const 2).deriv

theorem linearTest_smooth : ContDiff ℝ ∞ linearTest := by unfold linearTest; fun_prop

theorem CriticalData.linear_region (h : CriticalData g J f S) :
    ∃ V, CriticalRegion g f S V ∧ ∀ᶠ C : ℝ in atTop, ∀ x ∈ V, ∀ ε > 0,
      |localTerm linearTest ε g f x - localTerm linearTest (ε/2) g f x / 2| ≤
        C * -localTerm (fun _ => 1) ε g f x := by
  apply h.region
  intro p hp hz
  obtain ⟨c,hc,hh⟩ := h.bound p hp hz
  let B (x : M) := 2 * |2 - metricScalarAt g x| / c + |f x - 2|
  have hb : Continuous B := by
    have h₁ := f.contMDiff.continuous
    have h₂ := (metricScalar_smooth g).continuous
    unfold B
    fun_prop
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (B p + 1)),
    tendsto_snd.eventually (hb.continuousAt.eventually (Iio_mem_nhds
      (show B p < B p + 1 by linarith))),tendsto_snd.eventually hh] with z hC hB hz'
  intro ε hε
  have hw : 0 ≤ f z.2 - metricScalarAt g z.2 := by
    change 0 ≤ sqField g f z.2
    rw [sqField_value h.normalized]
    exact gradSq_nonneg g f z.2
  simp only [localTerm,pole,linearTest_deriv,deriv_const',zero_mul,one_mul,zero_sub,
    sub_zero,zero_add]
  exact linear_scale_estimate (f z.2 - 2) (2 - metricScalarAt g z.2) hw hε hc hz'
    (le_trans (show B z.2 < B p + 1 from hB).le hC)

theorem CriticalData.linear_zero (h : CriticalData g J f S)
    (hz : remainder g f S (fun _ => 1) = 0) : remainder g f S linearTest = 0 := by
  obtain ⟨V,hV,hh⟩ := h.linear_region
  obtain ⟨C,hC⟩ := hh.exists
  have ht : Tendsto (fun ε : ℝ => ε/2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).div_const 2
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact half_pos hε
  have h₁ := h.limit hV linearTest_smooth
  have h₂ := h.limit hV (φ := fun _ => 1) contDiff_const
  have he : |remainder g f S linearTest - remainder g f S linearTest / 2| ≤
      C * -remainder g f S (fun _ => 1) := by
    apply le_of_tendsto_of_tendsto ((h₁.sub ((h₁.comp ht).div_const 2)).abs)
      (h₂.neg.const_mul C)
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    let L (ε : ℝ) := localTerm linearTest ε g f
    let A := localTerm (fun _ => 1) ε g f
    have hi : IntegrableOn (L ε) V (μg g) := (h.integrable linearTest_smooth hε).integrableOn
    have hi' : IntegrableOn (L (ε/2)) V (μg g) :=
      (h.integrable linearTest_smooth (half_pos hε)).integrableOn
    have ha : IntegrableOn A V (μg g) := (h.integrable contDiff_const hε).integrableOn
    have hm : ‖∫ x in V, L ε x - L (ε/2) x / 2 ∂μg g‖ ≤
        ∫ x in V, C * -A x ∂μg g := by
      apply norm_integral_le_of_norm_le (ha.neg.const_mul C)
      filter_upwards [ae_restrict_mem hV.opened.measurableSet] with x hx
      rw [Real.norm_eq_abs]
      exact hC x hx ε hε
    rw [Real.norm_eq_abs,integral_sub hi (hi'.div_const _),integral_div,integral_const_mul,
      integral_neg] at hm
    exact hm
  rw [hz,neg_zero,mul_zero,abs_nonpos_iff] at he
  linarith only [he]

end AncientKRF.Soliton
end

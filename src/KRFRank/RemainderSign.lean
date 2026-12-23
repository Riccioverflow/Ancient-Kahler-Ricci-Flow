import KRFRank.CriticalRegion

/-! # Sign of the remainder for tests with inward derivative at the critical curves -/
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

omit [CompactSpace M] in
theorem CriticalData.nonnegative (h : CriticalData g J f S) (x : M) :
    0 ≤ f x - metricScalarAt g x := by
  change 0 ≤ sqField g f x
  rw [sqField_value h.normalized]
  exact gradSq_nonneg g f x

omit [CompactSpace M] in
theorem CriticalData.sign (h : CriticalData g J f S) (p : M)
    (hp : gradFun g f p = 0) (hz : hessianProduct g p = 0) :
    ∀ᶠ x in 𝓝 p, hessianProduct g x ≤ 0 := by
  obtain ⟨c,hc,hh⟩ := h.bound p hp hz
  filter_upwards [hh] with x hx
  exact neg_nonneg.mp ((mul_nonneg hc.le (h.nonnegative x)).trans hx)

theorem CriticalData.constant_le (h : CriticalData g J f S) :
    remainder g f S (fun _ => 1) ≤ 0 := by
  apply h.remainder_le contDiff_const
  intro p hp hz
  filter_upwards [tendsto_fst.eventually (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioi 0),
    tendsto_snd.eventually (h.sign p hp hz)] with z hε hx
  have ht : 0 < z.1 := hε
  have hd := add_pos_of_nonneg_of_pos (h.nonnegative z.2) ht
  simp only [localTerm,pole,deriv_const',zero_mul,sub_zero,zero_add,one_mul]
  exact mul_nonpos_of_nonneg_of_nonpos ht.le (mul_nonpos_of_nonpos_of_nonneg hx (by positivity))

theorem CriticalData.test_le (h : CriticalData g J f S) (hφ : ContDiff ℝ ∞ φ)
    (ha : ∀ p, gradFun g f p = 0 → hessianProduct g p = 0 →
      0 < φ (f p) ∧ 0 < deriv φ (f p) * (2 - f p)) :
    remainder g f S φ ≤ 0 := by
  have h₁ := (contDiff_infty_iff_deriv.mp hφ).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  apply h.remainder_le hφ
  intro p hp hz
  obtain ⟨hA,hB⟩ := ha p hp hz
  have he : metricScalarAt g p = f p :=
    (sub_eq_zero.mp (show f p - metricScalarAt g p = 0 from sqField_zero h.normalized hp)).symm
  have hf : Continuous (fun z : ℝ × M => f z.2) := f.contMDiff.continuous.comp continuous_snd
  have hr : Continuous (fun z : ℝ × M => metricScalarAt g z.2) :=
    (metricScalar_smooth g).continuous.comp continuous_snd
  have hl := (h₂.continuous.comp hf).mul ((hf.sub hr).add continuous_fst)
  have hu := (h₁.continuous.comp hf).mul ((continuous_const (y := (2:ℝ))).sub hr)
  have hlt : ∀ᶠ z in 𝓝 ((0:ℝ),p), deriv (deriv φ) (f z.2) *
      (f z.2 - metricScalarAt g z.2 + z.1) < deriv φ (f z.2) * (2 - metricScalarAt g z.2) :=
    hl.continuousAt.eventually_lt hu.continuousAt (by simpa only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,he,sub_self,add_zero,mul_zero] using hB)
  rw [nhds_prod_eq] at hlt
  filter_upwards [hlt.filter_mono (prod_mono nhdsWithin_le_nhds le_rfl),
    tendsto_fst.eventually (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioi 0),
    tendsto_snd.eventually (h.sign p hp hz),
    tendsto_snd.eventually ((hφ.continuous.comp f.contMDiff.continuous).continuousAt.eventually
      (Ioi_mem_nhds hA))] with z hl' hε hx hφx
  have ht : 0 < z.1 := hε
  have hφ' : 0 < φ (f z.2) := hφx
  have hd := add_pos_of_nonneg_of_pos (h.nonnegative z.2) ht
  unfold localTerm pole
  apply mul_nonpos_of_nonneg_of_nonpos ht.le
  apply add_nonpos
  · apply sub_nonpos.mpr
    field_simp
    exact hl'.le
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hφ'.le hx) (by positivity)

end AncientKRF.Soliton
end

import KRFRank.Compact
import KRFRank.VolumePolynomial

/-! # Normalized volume and mean curvature at the backward end of a compact surface -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open TwoPlanes Filter MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}


local instance volumeMeas : MeasurableSpace M := borel M
local instance volumeBorel : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M]


theorem AncientFlow.KappaSolution.compact_density_pos_four (h : F.KappaSolution J κ)
    (hd : n = 4) {t : ℝ} (ht : t ≤ 0) (x : M) : 0 < productDensity F t x := by
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 4 := by simpa using hd
  obtain ⟨b,a,c,hf,hr,hs,_⟩ := ricci_paired (h.kahler _ ht) (h.bk _ ht x) hm
  have hp (i : Fin 4) : 0 < ricciTensor (F.S.metric t) x (b i) (b i) :=
    h.compact_ricci_positive t ht x _ (by
      intro he
      have hc := hf i i
      simp [he] at hc)
  have ha := hp 0
  have hc := hp 2
  have hn := ricci_diagonal_norm (f := b) (r := fun i => if i.val < 2 then a else c) hf hr
  norm_num [hr,Fin.sum_univ_four] at ha hc hn
  rw [productDensity,density,hs,Metric.TensorInner.FiberMetric.normSq0S,hn]
  linarith only [mul_pos ha hc]

theorem AncientFlow.KappaSolution.integrated_density_pos_four (h : F.KappaSolution J κ)
    (hd : n = 4) {t : ℝ} (ht : t ≤ 0) : 0 < integratedDensity F t := by
  let μ := riemannianVolumeMeasure (𝓡 n) M (F.S.metric t)
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (F.S.metric t)
  have hp := h.compact_density_pos_four hd ht
  have hs : Function.support (productDensity F t) = univ :=
    eq_univ_of_forall fun x => (hp x).ne'
  exact (integral_pos_iff_support_of_nonneg (fun x => (hp x).le)
    (density_integrable F ht)).mpr (by rw [hs]; exact isOpen_univ.measure_pos μ univ_nonempty)

omit [ConnectedSpace M] in
theorem AncientFlow.KappaSolution.volume_growth_four (h : F.KappaSolution J κ)
    (hd : n = 4) :
    Tendsto (fun T : ℝ => totalVolume F (-T) / T^2) atTop (𝓝 (integratedDensity F 0 / 2)) ∧
    Tendsto (fun T : ℝ => integratedScalar F (-T) / T) atTop (𝓝 (integratedDensity F 0)) := by
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 4 := by simpa using hd
  have hl := tendsto_inv_atTop_zero (𝕜 := ℝ)
  constructor
  · have hv := (((hl.pow 2).const_mul (totalVolume F 0)).add
      (hl.const_mul (integratedScalar F 0))).add_const (integratedDensity F 0 / 2)
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add] at hv
    refine hv.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    rw [(volume_polynomial h.kahler h.bk hm (neg_nonpos.mpr hT.le)).2]
    field_simp
    ring
  have hs := (hl.const_mul (integratedScalar F 0)).add_const (integratedDensity F 0)
  rw [mul_zero,zero_add] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [(volume_polynomial h.kahler h.bk hm (neg_nonpos.mpr hT.le)).1]
  field_simp
  ring

theorem AncientFlow.KappaSolution.mean_limit_four (h : F.KappaSolution J κ)
    (hd : n = 4) :
    Tendsto (fun T : ℝ => T * integratedScalar F (-T) / totalVolume F (-T)) atTop (𝓝 2) := by
  obtain ⟨hv,hs⟩ := h.volume_growth_four hd
  have hp := h.integrated_density_pos_four hd le_rfl
  have hu := hs.div hv (by positivity)
  rw [show integratedDensity F 0 / (integratedDensity F 0 / 2) = 2 by field_simp] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  simp only [Pi.div_apply]
  rw [div_div_div_comm,show T / T^2 = T⁻¹ by field_simp,div_inv_eq_mul]
  ring

end AncientKRF
end

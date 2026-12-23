import KRFRank.HodgeFlow

/-! # Positive roots of the volume polynomial on compact κ-solution surfaces -/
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


attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel


theorem TwoPlanes.positive_roots {S C V : ℝ} (hs : 0 < S) (hc : 0 < C) (hv : 0 < V)
    (hd : 0 ≤ S^2 - 2 * V * C) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ (a = b ↔ S^2 - 2 * V * C = 0) ∧
      ∀ t : ℝ, V - t*S + t^2 * C / 2 = C / 2 * (a - t) * (b - t) := by
  let d := Real.sqrt (S^2 - 2 * V * C)
  have he : d^2 = S^2 - 2 * V * C := Real.sq_sqrt hd
  have hn : 0 ≤ d := Real.sqrt_nonneg _
  have hl : d < S := by nlinarith only [he,hs,hn,mul_pos hv hc]
  refine ⟨(S-d)/C,(S+d)/C,div_pos (sub_pos.mpr hl) hc,
    div_le_div_of_nonneg_right (by linarith only [hn]) hc.le,?_,?_⟩
  · rw [div_left_inj₀ hc.ne',← he,sq_eq_zero_iff]
    constructor <;> intro h <;> linarith only [h]
  intro t
  field_simp
  linarith only [he]

variable [CompactSpace M]

theorem AncientFlow.KappaSolution.volume_roots_four (h : F.KappaSolution J κ)
    (hd : n = 4) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ (a = b ↔ ricciDiscriminant (F.S.metric 0) = 0) ∧
      ∀ t : ℝ, t ≤ 0 → totalVolume F t = integratedDensity F 0 / 2 * (a - t) * (b - t) := by
  have hv : 0 < totalVolume F 0 := by rw [volume_area]; exact surfaceArea_pos _
  obtain ⟨a,b,ha,hb,he,hq⟩ := positive_roots (h.integrated_scalar_pos_four hd le_rfl)
    (h.integrated_density_pos_four hd le_rfl) hv (h.volume_discriminant_four hd le_rfl)
  rw [flow_discriminant]
  refine ⟨a,b,ha,hb,he,fun t ht => ?_⟩
  exact (volume_polynomial h.kahler h.bk (by simpa using hd) ht).2.trans (hq t)

theorem AncientFlow.KappaSolution.volume_square_iff_four (h : F.KappaSolution J κ)
    (hd : n = 4) :
    (∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, t ≤ 0 →
      totalVolume F t = integratedDensity F 0 / 2 * (T - t)^2) ↔
    (∀ t : ℝ, t ≤ 0 → ∃ f : C^∞⟮𝓡 n,M;ℝ⟯,
      RicciPotential (F.S.metric t) J f (meanScalarCurvature (F.S.metric t))) := by
  obtain ⟨a,b,ha,_,he,hq⟩ := h.volume_roots_four hd
  constructor
  · rintro ⟨T,_,hv⟩ t ht
    rw [h.potential_iff_four hd ht,← he]
    have hp := h.integrated_density_pos_four hd le_rfl
    have hx (s : ℝ) (hs : s ≤ 0) : (a-s)*(b-s) = (T-s)^2 := by
      apply mul_left_cancel₀ (show integratedDensity F 0 / 2 ≠ 0 by positivity)
      rw [← mul_assoc,← hq s hs, hv s hs]
    have hz := hx 0 le_rfl
    have hl := hx (-1) (by norm_num)
    have hu : a + b = 2*T := by linarith only [hz,hl]
    rw [show b = 2*T - a by linarith only [hu]] at hz
    have hd' : (a - T)^2 = 0 := by linarith only [hz]
    linarith only [sq_eq_zero_iff.mp hd',hu]
  intro hpot
  obtain rfl := he.mpr ((h.potential_iff_four hd le_rfl).mp (hpot 0 le_rfl))
  refine ⟨a,ha,fun t ht => ?_⟩
  rw [hq t ht,sq,mul_assoc]

end AncientKRF
end

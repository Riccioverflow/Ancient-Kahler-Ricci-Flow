import KRFRank.HodgeRoots

/-! # The double root determines the mean curvature and the Ricci potential coefficient -/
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
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}


open TwoPlanes


variable [CompactSpace M]

theorem AncientFlow.KappaSolution.normalization_four (h : F.KappaSolution J κ)
    (hd : n = 4) (hz : ricciDiscriminant (F.S.metric 0) = 0) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, t ≤ 0 →
      totalVolume F t = integratedDensity F 0 / 2 * (T - t)^2 ∧
      integratedScalar F t = integratedDensity F 0 * (T - t) ∧
      meanScalarCurvature (F.S.metric t) = 2/(T-t) ∧
      ∃ f : C^∞⟮𝓡 n,M;ℝ⟯, RicciPotential (F.S.metric t) J f (2/(T-t)) := by
  let S := integratedScalar F 0
  let C := integratedDensity F 0
  let T := S / C
  have hs : 0 < S := h.integrated_scalar_pos_four hd le_rfl
  have hc : 0 < C := h.integrated_density_pos_four hd le_rfl
  have hp : 0 < T := div_pos hs hc
  refine ⟨T,hp,fun t ht => ?_⟩
  have ht' : 0 < T - t := sub_pos.mpr (lt_of_le_of_lt ht hp)
  obtain ⟨hr,_⟩ := volume_polynomial h.kahler h.bk (by simpa using hd) ht
  have he : C * T = S := by unfold T; field_simp
  have hr' : integratedScalar F t = C * (T - t) := by
    rw [hr,mul_sub,he]
    change S - t*C = S - C*t
    ring
  have hv' : totalVolume F t = C / 2 * (T-t)^2 := by
    have hd' := (h.discriminant_four hd ht).trans hz
    rw [flow_discriminant,integrated_density_constant h.kahler h.bk (by simpa using hd) ht,hr'] at hd'
    change (C * (T-t))^2 - 2 * totalVolume F t * C = 0 at hd'
    apply mul_left_cancel₀ hc.ne'
    linarith only [hd']
  have hm : meanScalarCurvature (F.S.metric t) = 2 / (T-t) := by
    rw [meanScalarCurvature,← volume_area]
    change integratedScalar F t / totalVolume F t = _
    rw [hr',hv']
    field_simp
  refine ⟨hv',hr',hm,?_⟩
  rw [← hm]
  exact (h.potential_iff_four hd ht).mpr hz

end AncientKRF
end

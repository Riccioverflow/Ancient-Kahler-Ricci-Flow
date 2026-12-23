import KRFRank.HodgeIndex
import KRFRank.VolumeGrowth

/-! # Hodge index and propagation of the Ricci potential equation along the flow -/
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


variable [CompactSpace M]

omit [ConnectedSpace M] in
theorem TwoPlanes.volume_area (F : AncientFlow (𝓡 n) M) (t : ℝ) :
    totalVolume F t = surfaceArea (F.S.metric t) := by
  simp only [totalVolume,flowIntegral,integral_const,smul_eq_mul,mul_one,surfaceArea]

omit [ConnectedSpace M] in
theorem TwoPlanes.flow_discriminant (F : AncientFlow (𝓡 n) M) (t : ℝ) :
    ricciDiscriminant (F.S.metric t) =
      (integratedScalar F t)^2 - 2 * totalVolume F t * integratedDensity F t := by
  rw [volume_area]
  rfl

omit [ConnectedSpace M] in
theorem AncientFlow.KappaSolution.discriminant_four (h : F.KappaSolution J κ)
    (hd : n = 4) {t : ℝ} (ht : t ≤ 0) :
    ricciDiscriminant (F.S.metric t) = ricciDiscriminant (F.S.metric 0) := by
  rw [flow_discriminant,flow_discriminant]
  exact discriminant_conserved h.kahler h.bk (by simpa using hd) ht

theorem AncientFlow.KappaSolution.volume_discriminant_four (h : F.KappaSolution J κ)
    (hd : n = 4) {t : ℝ} (ht : t ≤ 0) :
    0 ≤ (integratedScalar F t)^2 - 2 * totalVolume F t * integratedDensity F t := by
  rw [← flow_discriminant]
  exact hodge_index (h.kahler t ht) (by simpa using hd)

theorem AncientFlow.KappaSolution.potential_iff_four (h : F.KappaSolution J κ)
    (hd : n = 4) {t : ℝ} (ht : t ≤ 0) :
    (∃ f : C^∞⟮𝓡 n,M;ℝ⟯,
      RicciPotential (F.S.metric t) J f (meanScalarCurvature (F.S.metric t))) ↔
    ricciDiscriminant (F.S.metric 0) = 0 := by
  rw [← h.discriminant_four hd ht]
  exact (discriminant_zero_iff (h.kahler t ht) (by simpa using hd)).symm

theorem AncientFlow.KappaSolution.integrated_scalar_pos_four (h : F.KappaSolution J κ)
    (hd : n = 4) {t : ℝ} (ht : t ≤ 0) :
    0 < integratedScalar F t := by
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 4 := by simpa using hd
  apply totalScalarCurvature_pos (F.S.metric t)
  intro x
  obtain ⟨b,a,c,hf,hr,hs,_⟩ := ricci_paired (h.kahler _ ht) (h.bk _ ht x) hm
  have hp (i : Fin 4) : 0 < ricciTensor (F.S.metric t) x (b i) (b i) :=
    h.compact_ricci_positive t ht x _ (by
      intro he
      have hc := hf i i
      simp [he] at hc)
  have ha := hp 0
  have hc := hp 2
  norm_num [hr] at ha hc
  rw [hs]
  positivity

end AncientKRF
end

import KRFRank.HodgeFlow
import KRFRank.HodgeGeneral
import DifferentialGeometry.Geometry.Curvature.CurvatureRicciContraction

/-! # Ricci potentials normalized by the spatial mean and the volume evolution -/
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


open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
open EntropyRigidity
open DifferentialGeometry.Geometry.Operator
variable {g : SmoothRiemannianMetric (𝓡 n) M} {t T : ℝ}

local notation "Fn" => C^∞⟮𝓡 n,M;ℝ⟯

/-- Both equations use the mean of the real scalar curvature. -/
def TwoPlanes.MeanPotential [CompactSpace M] (g : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M) : Prop :=
  ∃ f : Fn, (∀ x, ΔG g f x = metricScalarAt g x - meanScalarCurvature g) ∧
    RicciPotential g J f (4 * meanScalarCurvature g / (n:ℝ))

variable [CompactSpace M] [NeZero n]

theorem AncientFlow.KappaSolution.integrated_scalar_positive (h : F.KappaSolution J κ)
    (ht : t ≤ 0) : 0 < integratedScalar F t := by
  apply totalScalarCurvature_pos (F.S.metric t)
  intro x
  obtain ⟨b,hb⟩ := exists_orthonormal_basis (F.S.metric t) x
  rw [metricScalarAt_eq_sum_ricciTensor_orthonormal _ b hb]
  let : NeZero (Module.finrank ℝ (TangentSpace (𝓡 n) x)) :=
    ⟨by change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≠ 0
        rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  refine Finset.sum_pos (fun i _ => h.compact_ricci_positive t ht x (b i) ?_)
    Finset.univ_nonempty
  intro he
  have hc := hb i i
  simp [he] at hc

omit [ConnectedSpace M] in
theorem TwoPlanes.MeanPotential.density (h : MeanPotential (F.S.metric t) J)
    (hk : IsKahler (F.S.metric t) J) :
    integratedDensity F t = totalVolume F t * (1 - 2/(n:ℝ)) *
      (integratedScalar F t / totalVolume F t)^2 := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  obtain ⟨f,hf,he⟩ := h
  have ha := RicciPotential.density_eq hk hf (by simpa only [finrank_euclideanSpace_fin] using he)
  rw [finrank_euclideanSpace_fin,meanScalarCurvature] at ha
  rw [volume_area]
  exact ha

omit [ConnectedSpace M] in
theorem TwoPlanes.MeanPotential.inverse_mean_deriv (h : MeanPotential (F.S.metric t) J)
    (hk : IsKahler (F.S.metric t) J) (ht : t < 0) (hs : 0 < integratedScalar F t)
    (hv : 0 < totalVolume F t) :
    HasDerivAt (fun r => totalVolume F r / integratedScalar F r) (-(2/(n:ℝ))) t := by
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  apply ((volume_time F ht).div (total_scalar_time F ht) hs.ne').congr_deriv
  rw [h.density hk]
  field_simp
  ring

end AncientKRF
end

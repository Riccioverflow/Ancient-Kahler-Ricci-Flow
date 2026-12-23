import KRFRank.MeanNormalization
import KRFRank.EntropyFlow

/-! # The constant-test entropy along a normalized flow in any dimension -/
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
variable {g : SmoothRiemannianMetric (𝓡 n) M} {t T : ℝ}

local notation "Fn" => C^∞⟮𝓡 n,M;ℝ⟯

open DifferentialGeometry.Geometry.Operator
variable [CompactSpace M]

open DifferentialGeometry.Analysis.Sobolev.Intrinsic
open DifferentialGeometry.RicciFlow.Entropy

namespace TwoPlanes.NormalizedMean

theorem log_volume (h : NormalizedMean F T) (ht : t ≤ 0) :
    Real.log (totalVolume F t) - (n:ℝ)/2 * Real.log (T-t) =
      Real.log (totalVolume F 0) - (n:ℝ)/2 * Real.log T := by
  let f := fun s => Real.log (totalVolume F s) - (n:ℝ)/2 * Real.log (T-s)
  have hτ (s) (hs : s ≤ 0) : 0 < T-s := sub_pos.mpr (hs.trans_lt h.1)
  have hv : ContinuousOn (totalVolume F) (Iic 0) :=
    integral_continuous F (f := fun _ _ => 1) continuousOn_const
  have hc : ContinuousOn f (Icc t 0) :=
    ((hv.mono Icc_subset_Iic_self).log (fun s _ => (flow_volume_positive F s).ne')).sub
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).log
        (fun s hs => (hτ s hs.2).ne')))
  have hd (s) (hs : s ∈ Ico t 0) : HasDerivWithinAt f 0 (Ici s) s := by
    have h₁ := (volume_time F hs.2).log (flow_volume_positive F s).ne'
    have h₂ : HasDerivAt (fun u => T-u) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub T
    apply (h₁.sub ((h₂.log (hτ s hs.2.le).ne').const_mul ((n:ℝ)/2))).hasDerivWithinAt.congr_deriv
    have he := h.2 s hs.2.le
    rw [meanScalarCurvature,← volume_area] at he
    change integratedScalar F s / totalVolume F s = _ at he
    rw [neg_div,he]
    ring
  have he := constant_of_has_deriv_right_zero hc hd 0 (right_mem_Icc.mpr ht)
  simpa only [f,sub_zero] using he.symm

theorem ceiling_constant (h : NormalizedMean F T) (ht : t ≤ 0) :
    ceiling (F.S.metric t) (T-t) = ceiling (F.S.metric 0) T := by
  have hτ := sub_pos.mpr (ht.trans_lt h.1)
  have hT := h.1
  rw [ceiling,ceiling,h.2 t ht,h.2 0 le_rfl,sub_zero,
    ← volume_area,← volume_area,shift,shift,finrank_euclideanSpace_fin,
    Real.log_mul (by positivity) hτ.ne',Real.log_mul (by positivity) hT.ne',
    mul_div_cancel₀ _ hτ.ne',mul_div_cancel₀ _ hT.ne']
  linarith only [h.log_volume ht]

end TwoPlanes.NormalizedMean
end AncientKRF
end

import KRFRank.MeanPotential
import KRFRank.NormalizedVariation

/-! # The inverse spatial mean is affine when each Ricci class is proportional to the metric -/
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

def TwoPlanes.NormalizedMean (F : AncientFlow (𝓡 n) M) (T : ℝ) : Prop :=
  0 < T ∧ ∀ t ≤ 0, meanScalarCurvature (F.S.metric t) = (n:ℝ)/2/(T-t)

theorem TwoPlanes.flow_volume_positive (F : AncientFlow (𝓡 n) M) (t : ℝ) :
    0 < totalVolume F t := by
  rw [volume_area]
  exact surfaceArea_pos _

theorem AncientFlow.KappaSolution.inverse_mean [NeZero n] (h : F.KappaSolution J κ)
    (hp : ∀ s ≤ 0, MeanPotential (F.S.metric s) J) (ht : t ≤ 0) :
    totalVolume F t / integratedScalar F t =
      totalVolume F 0 / integratedScalar F 0 - t * (2/(n:ℝ)) := by
  have hv : ContinuousOn (totalVolume F) (Iic 0) :=
    integral_continuous F (f := fun _ _ => 1) continuousOn_const
  have hs : ContinuousOn (integratedScalar F) (Iic 0) :=
    integral_continuous F (f := F.S.scalar) F.onPast.scalarCont
  have hd (s : ℝ) : HasDerivAt (fun a => a * -(2/(n:ℝ))) (-(2/(n:ℝ))) s := by
    simpa using (hasDerivAt_id' s).mul_const (-(2/(n:ℝ)))
  have he := primitive_past (g := fun a => a * -(2/(n:ℝ)))
    (hv.div hs (fun s h' => (h.integrated_scalar_positive h').ne'))
    (fun s h' => ((hp s h'.le).inverse_mean_deriv (h.kahler s h'.le) h'
      (h.integrated_scalar_positive h'.le) (flow_volume_positive F s)).congr_deriv
      (hd s).deriv.symm) (fun s => (hd s).differentiableAt) ht
  simp only [Pi.div_apply,zero_mul,neg_zero,sub_zero,mul_neg,← sub_eq_add_neg] at he
  exact he

theorem AncientFlow.KappaSolution.normalized_mean [NeZero n] (h : F.KappaSolution J κ)
    (hp : ∀ s ≤ 0, MeanPotential (F.S.metric s) J) :
    ∃ T, NormalizedMean F T := by
  let T := (n:ℝ)/2 * (totalVolume F 0 / integratedScalar F 0)
  have hv := flow_volume_positive F 0
  have hs := h.integrated_scalar_positive le_rfl
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hT : 0 < T := by unfold T; positivity
  refine ⟨T,hT,fun t ht => ?_⟩
  have hh : T - t = (n:ℝ)/2 * (totalVolume F t / integratedScalar F t) := by
    rw [h.inverse_mean hp ht]
    unfold T
    field_simp
  rw [hh,meanScalarCurvature,← volume_area]
  change integratedScalar F t / totalVolume F t = _
  have h₁ := flow_volume_positive F t
  have h₂ := h.integrated_scalar_positive ht
  field_simp

omit [ConnectedSpace M] in
theorem TwoPlanes.NormalizedMean.variation [NeZero n] (h : NormalizedMean F T)
    (ht : t ≤ 0) (hp : MeanPotential (F.S.metric t) J) :
    ∃ f : Fn, (∀ x, ΔG (F.S.metric t) f x = F.S.scalar t x - (n:ℝ)/2/(T-t)) ∧
      ∀ (x : M) (v w : TangentSpace (𝓡 n) x),
        HasDerivWithinAt (fun s => (F.S.metric s).inner x v w / (T-s))
          (-(hessFun (F.S.metric t) f x v w + hessFun (F.S.metric t) f x (J x v) (J x w)) /
            (T-t)) (Iic 0) t := by
  obtain ⟨f,hf,he⟩ := hp
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hT := sub_pos.mpr (ht.trans_lt h.1)
  rw [h.2 t ht,show 4*((n:ℝ)/2/(T-t))/n = 2/(T-t) by field_simp; norm_num] at he
  rw [h.2 t ht] at hf
  exact ⟨f,hf,he.metric_deriv (F := F) h.1 ht⟩

end AncientKRF
end

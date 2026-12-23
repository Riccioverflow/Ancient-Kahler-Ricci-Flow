import KRFIdentify.LowerDimension
import KRFRank.ScaledRicci

/-! # Transfer of positive Ricci directions by smooth convergence of curvature -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF.Factor
set_option maxHeartbeats 1600000
variable {n : ℕ}
open scoped Eternal
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {T : ℕ → ℝ}
variable {o : M} {ht : ∀ i, 0 < T i}

namespace MarkedLimit

open Sphere Backward
open DifferentialGeometry.Topology.Morse
set_option backward.isDefEq.respectTransparency false
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
attribute [local instance] PositiveFactor.topology PositiveFactor.charted PositiveFactor.smooth
  PositiveFactor.t2 PositiveFactor.sigma PositiveFactor.simply PositiveFactor.compact
variable (c : MarkedLimit F o ht) {B : TangentJ (𝓡 n) c.P.M} {D : ℝ}




private def firstSlot {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y] [T2Space Y]
    (g : SmoothRiemannianMetric (𝓡 n) Y) (x : Y)
    (a b d : TangentSpace (𝓡 n) x) : TangentSpace (𝓡 n) x →ₗ[ℝ] ℝ where
  toFun v := paperRm g x v a b d
  map_add' v w := by
    have H := mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
    exact (congrArg Neg.neg (H.add_left v w a b d)).trans (neg_add _ _)
  map_smul' r v := paperRm_smul g x r v a b d

open LinearLimit

theorem transfer_positive (hk : F.Kahler J) (hb : F.HasBK J)
    (hkB : IsKahler c.P.metric B) (hbB : ∀ x, BKAt c.P.metric B x)
    (x : c.P.M) {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] (A : D →ₗ[ℝ] c.V x)
    (hp : ∀ v, v ≠ 0 → 0 < ricciTensor c.P.metric x (A v) (A v)) :
    ∀ᶠ i in atTop, ∀ v : D, v ≠ 0 →
      0 < ricciTensor (F.S.metric (-T (c.σ i))) (c.D i x)
        (c.dmap i x (A v)) (c.dmap i x (A v)) := by
  have he : ∀ᶠ i in atTop, ∀ v : D, v ≠ 0 →
      0 < ricciTensor (c.slice i) (c.D i x) (c.dmap i x (A v)) (c.dmap i x (A v)) := by
    by_contra! hn
    have hz (j : ℕ) : ∃ i ≥ j, ∃ v : D, ‖v‖ = 1 ∧
        ∀ a b d : c.V x, paperRm (c.slice i) (c.D i x)
          (c.dmap i x (A v)) (c.dmap i x a) (c.dmap i x b) (c.dmap i x d) = 0 := by
      obtain ⟨i,hij,v,hv,hh⟩ := frequently_atTop.mp hn j
      have k := c.kahler_slice hk i
      have b := c.bk_slice hk hb i (c.D i x)
      have h₀ := ricci_nonneg k _ b (c.dmap i x (A v))
      rw [metricRicciAt_apply_eq_ricciTensor] at h₀
      have e := (k.ricci_null_iff _ b _).mp (le_antisymm hh h₀)
      refine ⟨i,hij,‖v‖⁻¹ • v,norm_smul_inv_norm hv,?_⟩
      intro a b d
      rw [map_smul,map_smul,paperRm_smul,e,mul_zero]
    choose k hk' v hv hw using hz
    have hT : Tendsto k L atTop := (tendsto_atTop_mono hk' tendsto_id).mono_left cofinal
    obtain ⟨z,hz⟩ := compact_limit (fun i => (hv i).le)
    have h₁ : ‖z‖ = 1 := tendsto_nhds_unique hz.norm
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hv i).symm))
    apply (hp z (norm_ne_zero_iff.mp (h₁.trans_ne one_ne_zero))).ne'
    apply (hkB.ricci_null_iff x (hbB x) _).mpr
    intro a b d
    let H (i : ℕ) := (firstSlot (c.slice i) (c.D i x)
      (c.dmap i x a) (c.dmap i x b) (c.dmap i x d)).comp ((c.dmap i x).comp A)
    let G := (firstSlot c.P.metric x a b d).comp A
    have hlim : Tendsto (fun i => H (k i) (v i)) L (𝓝 (G z)) :=
      moving (A := H ∘ k) (B := G) (fun w => (c.tensor x (A w) a b d).comp hT) hz
    exact tendsto_nhds_unique hlim
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hw i a b d).symm))
  filter_upwards [he] with i hi v hv
  specialize hi v hv
  rwa [slice,F.dilate_metric,zero_sub,mul_neg_one,ricciTensor_scaleMetric] at hi

end MarkedLimit
end AncientKRF.Factor
end

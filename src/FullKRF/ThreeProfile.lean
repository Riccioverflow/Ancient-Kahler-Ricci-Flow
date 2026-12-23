import FullKRF.PinchBackward
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RoundBackwardSpaceForm

/-! # A common extinction time and the exact profile up to the last slice -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
variable [SimplyConnectedSpace M] [CompactSpace M]

theorem DimensionThree.profile (h : RealKappa F κ) (hi : F.IsTypeI) (hd : n = 3) :
    ∃ (T : ℝ) (hT : 0 < T),
      (∀ t ≤ 0, ∀ x : M, F.S.scalar t x = 3 / (2 * (T - t))) ∧
      (∀ (t : ℝ) (ht : t ≤ 0), F.S.metric t =
        scaleMetric ((T - t) / T) (div_pos (sub_pos.mpr (ht.trans_lt hT)) hT) (F.S.metric 0)) ∧
      ∀ x (v w : TangentSpace (𝓡 n) x), ricciTensor (F.S.metric 0) x v w =
        (F.S.scalar 0 x / 3) * (F.S.metric 0).inner x v w := by
  have hd' : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 3 := by
    rw [finrank_euclideanSpace_fin,hd]
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by omega
  obtain ⟨p,hp⟩ := (h.nc 0 le_rfl).exists_positive hdim
  have hn : Nonflat F := ⟨0,le_rfl,p,fun hz => hp.ne'
    (metricScalarAt_eq_zero_of_metricRm04At_eq_zero _ _ hz)⟩
  let a (i : ℕ) := -((i:ℝ)+1)
  let d (i : ℕ) := 1/((i:ℝ)+1)
  let c (i : ℕ) := 1/3 - d i / 4
  have ha : Tendsto a atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right atTop 1
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hd0 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : Tendsto c atTop (𝓝 (1/3)) := by
    simpa only [zero_div,sub_zero] using
      (tendsto_const_nhds (x := (1:ℝ)/3)).sub (hd0.div_const 4)
  have hl (i : ℕ) : c i < 1/3 := sub_lt_self _ (by unfold d; positivity)
  have hinit (i : ℕ) (x : M) (v : TangentSpace (𝓡 n) x) :
      c i * F.S.scalar (a i) x * (F.S.metric (a i)).inner x v v ≤
        F.S.ricciAt (a i) x (vec2 v v) := by
    have hh : d i ≤ 1 := (div_le_iff₀ (by positivity : 0 < (i:ℝ)+1)).mpr (by simp)
    have hcp : 0 < c i := by unfold c; linarith
    change _ ≤ metricRicciAt (F.S.metric (a i)) x (vec2 v v)
    rw [metricRicciAt_apply_eq_ricciTensor]
    exact pinched_before h hi hn hd hcp (hl i) (by unfold a; exact neg_neg_of_pos (by positivity)) x v
  have he := ancient_ricci_einstein_of_backward_pinching F.S F.onPast hd' ha hc hl hinit
  have hs := ancient_scalar_constant_of_backward_pinching F.S F.onPast hd' ha hc hl hinit
  have hu (t : ℝ) (ht : t ≤ 0) (x : M) : 0 < F.S.scalar t x := by
    obtain ⟨y,hy⟩ := (h.nc t ht).exists_positive hdim
    obtain ⟨R,hR⟩ := hs t ht
    exact hy.trans_eq ((hR y).trans (hR x).symm)
  obtain ⟨hT,hr,hm⟩ := ancient_einstein3_roundScaling F.S F.onPast hd' hu hs he p
  refine ⟨_,hT,hr,hm,?_⟩
  intro x v w
  rw [← metricRicciAt_apply_eq_ricciTensor]
  exact he 0 le_rfl x v w

end Paper
end AncientKRF
end

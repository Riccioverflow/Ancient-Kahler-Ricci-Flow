import FullKRF.ParabolicChart
import FullKRF.WindowMixed

/-! # Uniform-in-time pointed comparisons to the ancient limit -/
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

variable {n : ℕ} {κ b t : ℝ}
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {B : WindowSequence.{u} n κ}


namespace WindowExtraction
variable (c : WindowExtraction B) [NeZero n] {R ε : ℝ}

include c in
theorem canonical (hn : B.Noncollapsing) (hx : ∀ i, NoncompactSpace (B.M i))
    (hv : ∀ i, (B.S i).scalar 0 (B.point i) = 1) (hR : 0 < R) (he : 0 < ε) (p : ℕ) :
    ∃ i, Nonempty (ParabolicChart (B.S i) (B.J i) (B.point i) κ R ε p) := by
  let : ConnectedSpace c.P.M := c.connected
  let : NoncompactSpace c.P.M := c.noncompact hx
  let K := riemannianClosedBallOf (c.S.metric 0) c.P.basepoint (R+1)
  have hK : IsCompact K := c.compact_ball _
  obtain ⟨σ,hσ,hJ⟩ := c.structures
  obtain ⟨G,hG,hmix⟩ := c.mixed_time hR
  obtain ⟨_,_,hA⟩ := c.local_pullbacks le_rfl
  let δ := (ε/2) / (((p:ℝ)+1)^2 + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsum : (((p:ℝ)+1)^2 + 1) * δ < ε := by
    unfold δ
    rw [mul_div_cancel₀ _ (by positivity : ((p:ℝ)+1)^2 + 1 ≠ 0)]
    exact half_lt_self he
  have hm := c.compact_time hG (-R) K hK p _ hδ
  have hd := hmix K hK p _ hδ
  have hr : 0 < δ / ((n:ℝ)+1) := by positivity
  have hj := hJ.intrinsic (c.S.metric 0) hK hr
  have hr' : δ / ((n:ℝ)+1) ≤ δ :=
    div_le_self hδ.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hb := c.capture hR (show R < R+1 by linarith)
  obtain ⟨j,hj',⟨U,ho,hU,hs,hg⟩,⟨h₁,h₃⟩,h₂,_,V,hv',hV,_,_,_,hk⟩ :=
    (hj.and (hσ.tendsto_atTop.eventually ((hG K hK).and ((hm.and hd).and (hb.and (hA K hK)))))).exists
  refine ⟨c.index (σ j),⟨{
                           X := c.P.M
                           F := c.ancient
                           L := c.complex
                           solution := c.solution hn
                           o := c.P.basepoint
                           unit := c.value le_rfl hv
                           φ := c.chart (σ j)
                           center := c.center _
                           K := K
                           compact := hK
                           model_ball := riemannianClosedBallOf_mono _ _ (by linarith : R ≤ R+1)
                           flow_ball := h₂.trans (image_mono ?_)
                           U := U ∩ V
                           openU := ho.inter hv'
                           inside := subset_inter hU hV
                           source := inter_subset_left.trans hs
                           g := G (σ j)
                           Jpull := c.pulledJ (σ j)
                           metric := fun t _ z hz => hg t z hz.1
                           complex := fun z hz => hk z hz.2
                           radius_pos := hR
                           δ := δ
                           positive := hδ
                           small := lt_of_le_of_lt (le_mul_of_one_le_left hδ.le
                             (by linarith [sq_nonneg ((p:ℝ)+1)])) hsum
                           total_small := hsum
                           metric_error := ?_
                           mixed_error := h₃
                           complex_frame := fun z hz => complexFrameSq_bound (δ := δ) _ _ _ z (hj' z hz)
                           complex_error := fun z hz v => (hj' z hz v).trans
                             (mul_le_mul_of_nonneg_right hr' (Real.sqrt_nonneg _)) }⟩⟩
  · intro z hz
    exact le_of_lt (show riemannianEDistOf (c.S.metric 0) c.P.basepoint z < ENNReal.ofReal (R+1) from hz)
  · intro t ht
    change metricDerivNormSupOn K p (G (σ j) t) (c.S.metric t) (c.S.metric 0) ≤ δ
    rw [c.zero]
    exact (h₁ t ht).le

end WindowExtraction

namespace FiniteKahler

theorem canonical_index (n : ℕ) [NeZero n] (κ : ℝ) {R ε : ℝ}
    (hR : 0 < R) (he : 0 < ε) (p : ℕ) :
    ∃ i, ∀ P : FiniteSample.{u} n κ 4 i, NoncompactSpace P.X →
      P.rescaled.scalar 0 P.p = 1 → Nonempty (ParabolicChart P.rescaled P.J P.p κ R ε p) := by
  by_contra! h
  choose D hx hv hbad using h
  let B := FiniteSample.sequence D (by norm_num)
  obtain ⟨c⟩ := B.extract
  have hn : B.Noncollapsing := FiniteSample.noncollapsed D _
  obtain ⟨i,hi⟩ := c.canonical hn hx hv hR he p
  exact (hbad i).false hi.some

end FiniteKahler
end Paper
end AncientKRF
end

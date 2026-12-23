import FullKRF.PicRoundOpen
import FullKRF.PicRoundSlice
import FullKRF.ShrinkModuli

/-! # Pinching pulled back from one strictly PIC₂ backward limit -/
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


open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
open RealBackward DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Metric.Convergence
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
open Isotropic.Deform
variable [ConnectedSpace M] [CompactSpace M]
variable [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] {B : Train F κ}

theorem round_large_scales (c : Seed B)
    (h : LimitShrinker ((limit c).metric (-1)) κ)
    (hd : 3 ≤ n) (hu : StrictPIC2 ((limit c).metric (-1)))
    {δ : ℝ} (hδ : δ ∈ Ioo 0 (1/(n:ℝ))) :
    ∀ᶠ i in atTop, Isotropic.Deform.floor (F.S.metric (-B.T (index c i))) δ ∧
      Strict (F.S.metric (-B.T (index c i))) δ := by
  let : CompactSpace (space c).M := compact_moving_limit c (by omega)
  let : ConnectedSpace (space c).M := c.targetConn
  have hdif := diffeo_of_compact_limit c inferInstance
  obtain ⟨_,hf⟩ := h.potential
  have hr : RoundModel (metric c 0) (1/(2*((n:ℝ)-1))) := by
    have hh := hf.round_model hd hu
    change RoundModel (metric c (-1+1)) _ at hh
    rwa [neg_add_cancel] at hh
  obtain ⟨g,hg,hinner⟩ := diagonal_models c 0 zero_lt_one
  have hs := hr.strict_eventually (hg univ isCompact_univ 2) (by omega) hδ.1
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hp := hr.floor_eventually (hg univ isCompact_univ 2) hδ.1
    (by rw [mul_comm]; exact (lt_div_iff₀ hn).mp hδ.2)
  filter_upwards [hs,hp,hinner univ isCompact_univ,hdif] with i hi hi' hdata hdiff
  obtain ⟨e,he⟩ := hdiff
  obtain ⟨U,_,hU,hg'⟩ := hdata
  have hi0 : pullbackMetricCross ((B.term (index c i)).metric 0) e = g i := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [pullbackMetricCross_inner,he]
    exact (hg' x (hU (mem_univ x)) v w).symm
  have h₁ := (show Pinched (g i) δ from hi').pull e.symm
  have h₂ := hi.pull e.symm
  rw [← hi0,pullbackMetricCross_trans,Diffeomorph.symm_trans_self,pullbackMetricCross_refl,
    Train.term,F.dilate_metric,zero_sub,mul_neg_one,pinched_scale] at h₁
  rw [← hi0,pullbackMetricCross_trans,Diffeomorph.symm_trans_self,pullbackMetricCross_refl,
    Train.term,F.dilate_metric,zero_sub,mul_neg_one,strict_scale] at h₂
  exact ⟨h₁,h₂⟩

end Paper
end AncientKRF
end

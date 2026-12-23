import FullKRF.RealBlowdown

/-! # Uniform backward scalar and Ricci estimates from any sequence of scales -/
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

open DifferentialGeometry.RicciFlow
variable [CompactSpace M] [SimplyConnectedSpace M]

def NearEinstein (F : AncientFlow (𝓡 n) M) (ε T : ℝ) : Prop :=
  ∀ x : M, |T * metricScalarAt (F.S.metric (-T)) x - (n:ℝ)/2| < ε ∧
    ∀ v : TangentSpace (𝓡 n) x,
      (1/2-ε) * (F.S.metric (-T)).inner x v v ≤ T * ricciTensor (F.S.metric (-T)) x v v

theorem near_einstein_scales [NeZero n] [T2Space (TangentBundle (𝓡 n) M)]
    {B : Train F κ} (c : Seed B) (hd : 2 ≤ n) (h : ModuliLimit c)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∀ᶠ i in atTop, NearEinstein F ε (B.T (index c i)) := by
  let : CompactSpace (space c).M := compact_moving_limit c hd
  obtain ⟨g,hg,he⟩ := global_blowdown c hd
  obtain ⟨_,_,hG,hs⟩ := symmetric_blowdown c hd h
  have hh := Metric.tendstoUniformlyOn_iff.mp
    ((hg 2).tendstoUniformlyOn_metricScalarAt isCompact_univ) ε hε
  have hr := strict_lower_of_limit (hg 2) (fun x v => hG x v v)
    (sub_nonneg.mpr hε') (sub_lt_self _ hε)
  filter_upwards [he,hh,hr] with i hi hu hl
  obtain ⟨e,hg'⟩ := hi
  let T := B.T (index c i)
  have ht : 0 < T := B.pos _
  let S := scaleMetric T⁻¹ (inv_pos.mpr ht) (F.S.metric (-T))
  have hp : pullbackMetricCross (g i) e.symm = S := by
    rw [hg',pullbackMetricCross_trans,Diffeomorph.symm_trans_self,pullbackMetricCross_refl]
  intro x
  constructor
  · have h₁ := hu (e.symm x) (mem_univ _)
    rw [Real.dist_eq,hs,abs_sub_comm] at h₁
    have heq : metricScalarAt S x = metricScalarAt (g i) (e.symm x) := by
      rw [← hp]
      exact metricScalarAt_localPull (g i) e.symm e.symm.isLocalDiffeomorph x
    rw [← heq,show metricScalarAt S x = (T⁻¹)⁻¹ * metricScalarAt (F.S.metric (-T)) x from
      scalar_scale _ (inv_pos.mpr ht) _,inv_inv] at h₁
    exact h₁
  intro v
  have h₂ : (1/2-ε) * S.inner x v v ≤ ricciTensor S x v v := by
    rw [← hp,pullbackMetricCross_inner,ricciTensor_pullbackMetricCross]
    exact hl _ _
  unfold S at h₂
  rw [scaleMetric_inner,ricciTensor_scaleMetric] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ ht.le
  rw [mul_left_comm T,mul_inv_cancel_left₀ ht.ne'] at h₃
  exact h₃

theorem near_einstein_past (h : RealKappa F κ) (hi : F.IsTypeI) (hn : Nonflat F)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∀ᶠ T in atTop, NearEinstein F ε T := by
  by_contra hf
  obtain ⟨T,ht,hT⟩ := exists_seq_forall_of_frequently (not_eventually.mp hf)
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨N,hp,hu,hnz,htan,c,hc⟩ := lemma_2_9_ii h hi hn p T ht
  obtain ⟨i,hi'⟩ := (near_einstein_scales c hn.two_le hc hε hε').exists
  exact hT (index c i + N) hi'

end Paper
end AncientKRF
end

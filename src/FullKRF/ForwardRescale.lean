import FullKRF.ForwardSamples
import FullKRF.Pick

/-! # Controlled terminal samples of an extended ancient solution -/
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
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.RicciFlow

namespace Forward

variable [CompactSpace M] {T : ℝ}

variable [NeZero n] [ConnectedSpace M] (P : FlowTo (F.S.metric (-1)) T)

omit [ConnectedSpace M] in
theorem sample {Q : ℝ} (hq : 0 < Q) (ht : t < T) :
    ∃ A : AncientFlow (𝓡 n) M, ∀ s : ℝ, A.S.metric s =
      scaleMetric Q hq ((joined P).metric (t + s / Q)) := by
  obtain ⟨u,htu,hu⟩ := exists_between ht
  refine ⟨enlarged (slice P hu) (sub_neg.mpr htu) hq,fun s => ?_⟩
  change scaleMetric Q hq ((joined P).metric (u + (t - u + s/Q))) = _
  rw [← add_assoc,add_sub_cancel]

theorem samples {K : ℝ} (hK : 0 < K) (p : ℕ → M) {τ Q : ℕ → ℝ}
    (ht : ∀ i, τ i ∈ Ico (1/2) T) (hq : ∀ i, 0 < Q i) (hq' : ∀ i, 1 ≤ Q i)
    (hb : ∀ i, ∀ r ≤ τ i, ∀ x, rmNorm ((joined P).metric r) x ≤ Q i * K) :
    ∃ B : Samples n M, B.point = p ∧ ∀ i, ∀ s : ℝ,
      (B.flow i).S.metric s = scaleMetric (Q i) (hq i) ((joined P).metric (τ i + s / Q i)) := by
  choose A ha using fun i => sample P (hq i) (ht i).2
  obtain ⟨c,hc,hvol⟩ := volume_rescaled P
  refine ⟨⟨A,p,K,hK,?_,c,hc,?_⟩,rfl,ha⟩
  · intro i s hs x
    rw [ha,rmNorm_scale,← div_eq_inv_mul,div_le_iff₀ (hq i),mul_comm]
    exact hb i _ (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs (hq i).le)) x
  intro i r hr hr' hK'
  have hti : 0 ≤ τ i := le_trans (by norm_num) (ht i).1
  rw [ha,zero_div,add_zero,joined_right P hti]
  apply hvol _ ⟨hti,(ht i).2⟩ (ht i).1 _ (hq i) (hq' i) _ hr hr'
  intro u hu y
  rw [← joined_right P hu.1]
  calc
    _ ≤ r^2 * (Q i * K) := mul_le_mul_of_nonneg_left (hb i u hu.2 y) (sq_nonneg _)
    _ = Q i * (r^2 * K) := by ring
    _ ≤ Q i := mul_le_of_le_one_right (hq i).le hK'

end Forward

end Paper
end AncientKRF
end

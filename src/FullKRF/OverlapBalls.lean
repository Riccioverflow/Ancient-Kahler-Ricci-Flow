import FullKRF.MarkedChart
import FullKRF.PointedBalls

/-! # Uniform source and target margins around a point in the inner tube -/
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

variable {m : ℕ} {ε : ℝ} {x z : M}

theorem overlap_margins {η : ℝ} (hp : 0 < η) (hl : η ≤ ε)
    (he : ε ≤ tubeThreshold m 1) :
    leafDiameter m (1/m) + η⁻¹/10 < η⁻¹/5 ∧
    2*(η⁻¹/5) + ε⁻¹/2 ≤ η⁻¹ - η := by
  have h := one_div_le_one_div_of_le hp (hl.trans (he.trans (min_le_right _ _)))
  rw [one_div η,one_div (_⁻¹),inv_inv] at h
  have h₁ := leafDiameter_nonneg m (1/m)
  have h₂ := leafDiameter_nonneg m 1
  have h₃ := hl.trans (he.trans (min_le_left _ _))
  have h₄ := one_div_le_one_div_of_le hp hl
  rw [one_div,one_div] at h₄
  constructor <;> linarith

omit [SigmaCompactSpace M] [T2Space M] in
theorem inside_ball (G : SmoothRiemannianMetric (𝓡 n) M) {U : Set M} {r s R : ℝ}
    (hu : riemannianBallOf G x R ⊆ U) (hz : z ∈ riemannianBallOf G x r)
    (hr : 0 < r) (hs : 0 < s) (hb : r + s ≤ R) : riemannianBallOf G z s ⊆ U := by
  intro q hq
  apply hu
  apply lt_of_le_of_lt (riemannianEDistOf_triangle G x z q)
  refine (ENNReal.add_lt_add hz hq).trans_le ?_
  rw [← ENNReal.ofReal_add hr.le hs.le]
  exact ENNReal.ofReal_le_ofReal hb

namespace MarkedChart
omit [SigmaCompactSpace M]
variable (P : MarkedChart G J x m κ ε)

theorem overlap_balls (he : ε ≤ tubeThreshold m 1) (hn : (n:ℝ)*ε ≤ 1/2)
    (hz : z ∈ P.W) :
    ∃ h : z ∈ P.D.C.U,
      riemannianBallOf (scaleMetric (metricScalarAt G x) P.D.positive G) z (ε⁻¹/2) ⊆ P.D.C.U ∧
      riemannianBallOf P.D.H (P.D.C.φ ⟨z,h⟩).val (ε⁻¹/2) ⊆ P.D.C.V := by
  obtain ⟨hp,ht⟩ := hz
  let u : P.D.C.U := ⟨z,hp⟩
  have hi := P.D.C.positive
  have hε := hi.trans_le P.D.le
  obtain ⟨ha,hb⟩ := overlap_margins hi P.D.le he
  have hu : (P.D.C.φ u).val ∈ riemannianBallOf P.D.H P.D.y (P.D.η⁻¹/5) :=
    (P.P.B P.P.top).tube_subset_ball ((P.P.einstein P.P.top).maximal_small P.P.max_lower)
      (leafDiameter_nonneg _ _) (by positivity) ha ht
  have hf (w : P.D.C.U) : P.D.C.errorSq w ≤ P.D.η^2 :=
    (le_add_of_nonneg_left (P.D.C.complexSq_nonneg _ _ _)).trans (P.D.error w)
  have hu' := P.D.C.inverse_ball hf
    (by rw [finrank_euclideanSpace_fin]; exact (mul_le_mul_of_nonneg_left P.D.le
      (Nat.cast_nonneg n)).trans hn)
    (by linarith [show 0 < ε⁻¹ by positivity,show 0 < P.D.η⁻¹ by positivity]) (P.D.C.φ u) hu
  rw [P.D.C.φ.symm_apply_apply] at hu'
  exact ⟨hp,inside_ball _ P.D.C.source_inner hu' (by positivity) (by positivity) hb,
    inside_ball _ P.D.C.target_inner hu (by positivity) (by positivity)
      (by linarith [show 0 < P.D.η⁻¹ by positivity])⟩

end MarkedChart

end Paper
end AncientKRF
end

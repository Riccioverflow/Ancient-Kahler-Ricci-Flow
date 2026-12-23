import FullKRF.ObcCutoff

/-! # Spatial and past lower supports for the quartic cutoff -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Paper.Orthogonal


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

open Filter Set Harnack Harnack.Jets Harnack.Height
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Family
open scoped Topology
variable {S : SolutionFamily (I := I) (M := M)} {x : M} {f k : ℝ → M → ℝ}
  {a b c t A D L : ℝ}

theorem cut_high (h : Raw S k D A t x f) (hA : 0 ≤ A) (hx : 1 ≤ k t x)
    (hi : 0 < cutoff (k t x)) : CutLower S k D A t x (fun s y => 1 - (f s y - 1)^4) := by
  have h₀ : 0 ≤ f t x - 1 := by rw [h.eq]; linarith
  have h₁ : f t x - 1 ≤ 1 := by rw [h.eq]; linarith [cutoff_inside hi]
  have hb (r s : ℝ) (he : r ≤ s) : 1 - (s - 1)^4 ≤ cutoff r :=
    le_trans (by linarith only [dominates he] : 1 - (s - 1)^4 ≤ 2 - profile r) (le_max_left _ _)
  obtain ⟨hj,hs⟩ := subtract_quartic h.jet
  refine ⟨?_,h.spatial.mono (fun _ hy => hb _ _ hy),h.past.mono (fun _ hy => hb _ _ hy),
    ⟨hj.reg,hj.eqn.1,rfl⟩,?_,?_⟩
  · have hpos : 0 < 2 - profile (k t x) :=
      (lt_max_iff.mp hi).resolve_right (lt_irrefl _)
    rw [h.eq,cutoff,max_eq_left hpos.le,high hx]
    ring
  · rw [hs]
    exact mul_le_mul (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 16)
      (pow_le_one₀ h₀ h₁)) h.slope (metric_inner_self_nonneg _ _ _) (by norm_num)
  · rw [hj.eqn.2]
    have h₂ := mul_le_mul_of_nonneg_left h.slope (by positivity : 0 ≤ 12*(f t x-1)^2)
    have h₃ := mul_le_mul_of_nonneg_left h.lower (by positivity : 0 ≤ 4*(f t x-1)^3)
    have h₄ := mul_le_of_le_one_left (sq_nonneg D) (pow_le_one₀ h₀ h₁ (n := 2))
    have h₅ := mul_le_of_le_one_left hA (pow_le_one₀ h₀ h₁ (n := 3))
    linarith only [h₂,h₃,h₄,h₅]

theorem cut_low (S : SolutionFamily (I := I) (M := M)) (D : ℝ) (hA : 0 ≤ A)
    (hx : k t x < 1) (hc : ContinuousAt (fun p : ℝ × M => k p.1 p.2) (t,x)) :
    CutLower S k D A t x (fun _ _ => 1) := by
  have h := constant S x t 1
  have hn := hc.eventually (gt_mem_nhds hx)
  have c : ContinuousAt (fun y : M => (t,y)) x :=
    (continuous_const.prodMk continuous_id).continuousAt
  have d : ContinuousAt (fun s : ℝ => (s,x)) t :=
    (continuous_id.prodMk continuous_const).continuousAt
  refine ⟨(cutoff_flat hx.le).symm,?_,?_,⟨h.reg,h.eqn.1,rfl⟩,?_,?_⟩
  · filter_upwards [c.eventually hn] with y hy
    exact (cutoff_flat (show k t y < 1 from hy).le).ge
  · filter_upwards [d.continuousWithinAt.tendsto.eventually hn] with s hy
    exact (cutoff_flat (show k s x < 1 from hy).le).ge
  · rw [slopeSq,gradientFun_const,map_zero]
    positivity
  · rw [h.eqn.2]
    positivity

end AncientKRF.Paper.Orthogonal
end

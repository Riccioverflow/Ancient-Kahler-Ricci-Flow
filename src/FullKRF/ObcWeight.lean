import FullKRF.ObcCutSupport

/-! # A continuous weight with a controlled reciprocal on the positive set -/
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

theorem scale_raw (h : Raw S k 1 A t x f) (hd : 0 < D) :
    Raw S (fun s y => D * k s y) D (D*A) t x (fun s y => D * f s y) := by
  have hj := h.jet.weight (fun _ => D) (hasDerivAt_const t _)
  refine ⟨by rw [h.eq],h.spatial.mono (fun _ hy => mul_le_mul_of_nonneg_left hy hd.le),
    h.past.mono (fun _ hy => mul_le_mul_of_nonneg_left hy hd.le),
    ⟨hj.reg,hj.eqn.1,rfl⟩,?_,?_⟩
  · rw [slope_scale h.jet.reg]
    exact mul_le_of_le_one_right (sq_nonneg D) (by simpa using h.slope)
  · rw [hj.eqn.2,zero_mul,zero_add,← mul_neg]
    exact mul_le_mul_of_nonneg_left h.lower hd.le

def window (k : ℝ → M → ℝ) (a t : ℝ) (x : M) := (t-a) * cutoff (k t x)^2

structure Upper (S : SolutionFamily (I := I) (M := M)) (W : ℝ → M → ℝ)
    (t : ℝ) (x : M) (l : ℝ → M → ℝ) : Prop where
  eq : l t x = 4 / W t x
  space : ∀ᶠ y in 𝓝 x, 0 < W t y ∧ 4 / W t y ≤ l t y
  past : ∀ᶠ s in 𝓝[<] t, 0 < W s x ∧ 4 / W s x ≤ l s x
  jet : ScalarJet S t x l (heat S t x l)
  lower : -(l t x)^2 / 2 ≤ heat S t x l

theorem upper_of_cut (h : CutLower S k D A t x f) (hA : 0 ≤ A)
    (ht : a < t) (hi : 0 < cutoff (k t x))
    (hd : (t-a)*(2*(4*A+12*D^2)+128*D^2) ≤ 1) :
    Upper S (window k a) t x (fun s y => 4 / ((s-a)*f s y^2)) := by
  have hp : 0 < f t x := h.eq.symm ▸ hi
  have hj := barrier_heat h.jet ht hp (h.eq.trans_le (cutoff_le _))
    (by positivity) h.upper h.slope hd
  have aux (s : ℝ) (y : M) (hs : a < s) (hf : 0 < f s y) (hu : f s y ≤ cutoff (k s y)) :
      0 < window k a s y ∧ 4 / window k a s y ≤ 4 / ((s-a)*f s y^2) := by
    have he := mul_pos (sub_pos.mpr hs) (pow_pos hf 2)
    have hw := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf.le hu 2) (sub_nonneg.mpr hs.le)
    exact ⟨he.trans_le hw,div_le_div_of_nonneg_left (by norm_num) he hw⟩
  refine ⟨by rw [h.eq,window],?_,?_,hj.1,hj.2⟩
  · filter_upwards [h.spatial,h.jet.reg.first.self_of_nhds.continuousAt.eventually
      (lt_mem_nhds hp)] with y hy hy'
    exact aux t y ht hy' hy
  · filter_upwards [h.past,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht),
      mem_nhdsWithin_of_mem_nhds (h.jet.eqn.1.continuousAt.eventually (lt_mem_nhds hp))]
      with s hs h₁ h₂
    exact aux s x h₁ h₂ hs

end AncientKRF.Paper.Orthogonal
end

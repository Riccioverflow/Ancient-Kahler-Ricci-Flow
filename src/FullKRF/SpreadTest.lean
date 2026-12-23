import FullKRF.SpreadMaximum
import FullKRF.SpreadPolynomial
import FullKRF.SpreadCut

/-! # Lower tests in the constant region of a scalar barrier -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M}

namespace ScalarSpread
open RealPropagation
open Propagation
open Harnack hiding clock penalty
open Harnack.Height Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 1100000
variable [SigmaCompactSpace M] {F : AncientFlow I M} {K a b L B T : ℝ}

variable {q w P Z A c : ℝ} {N : ℕ}

variable {d : ℝ → M → ℝ}

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem strict_square (hq : 0 < q) (ha : a < t) (hc : 0 < c)
    (he : f t x = cut (level P a q d t x)) (hf : 0 < f t x)
    (hs : ∀ᶠ y in 𝓝 x, f t y ≤ cut (level P a q d t y))
    (ht : ∀ᶠ s in 𝓝[<] t, f s x ≤ cut (level P a q d s x))
    (j : ScalarJet F.S t x f r)
    (hr : (-(N:ℝ)*weight N a q c t / span a q t)*(f t x)^2 +
      weight N a q c t*(2*f t x*r-2*slopeSq (F.S.metric t) (f t) x) < 0) :
    StrictTest F (bump N P a q c d) t x := by
  refine ⟨fun u y => weight N a q c u * (f u y)^2,?_,?_,?_,_,hr,
    (square j).weight _ (weight_deriv N c hq ha.le)⟩
  · rw [bump,← he]
  · filter_upwards [hs,j.reg.first.self_of_nhds.continuousAt.eventually
      (lt_mem_nhds hf)] with y hy hy'
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hy') hy 2)
      (weight_pos N hc hq ha.le).le
  · filter_upwards [ht,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha),
      mem_nhdsWithin_of_mem_nhds (j.eqn.1.continuousAt.eventually (lt_mem_nhds hf))]
      with s hs' has hs''
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hs'') hs' 2)
      (weight_pos N hc hq (le_of_lt has)).le

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem inner_test (F : AncientFlow I M) (hp : 0 ≤ P) (hq : 0 < q) (ha : a < t)
    (hc : 0 < c) (hn : decay P < (N:ℝ)) (hl : level P a q d t x < 1)
    (hu : ContinuousAt (fun z : ℝ × M => level P a q d z.1 z.2) (t,x)) :
    StrictTest F (bump N P a q c d) t x := by
  have hs := hu.comp (f := fun y => (t,y)) (continuous_const.prodMk continuous_id).continuousAt
  have ht := hu.comp (f := fun s => (s,x)) (continuous_id.prodMk continuous_const).continuousAt
  apply strict_square hq ha hc (f := fun _ _ => 1) (cut_flat hl.le).symm
    zero_lt_one _ _ (constant F.S x t 1)
  · rw [slopeSq,gradientFun_const,map_zero]
    have hv := weight_pos N hc hq ha.le
    have hw := span_pos hq ha.le
    have hN := (decay_pos hp).trans hn
    simp only [mul_zero,sub_zero,add_zero,one_pow,mul_one]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hv) hw
  · filter_upwards [hs.eventually (gt_mem_nhds hl)] with y hy
    exact (cut_flat (show level P a q d t y < 1 from hy).le).ge
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (ht.eventually (gt_mem_nhds hl))] with s hs'
    exact (cut_flat (show level P a q d s x < 1 from hs').le).ge

end ScalarSpread
end AncientKRF
end

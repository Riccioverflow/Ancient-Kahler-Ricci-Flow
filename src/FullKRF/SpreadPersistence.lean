import FullKRF.SpreadSeed
import FullKRF.SpreadCompare

/-! # A power law for the past scalar curvature in a real Type-I flow -/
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

variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]
  [T2Space (TangentBundle I M)]

private theorem terminal (hr : Nonneg F) (hk : Cap F K) (o : M)
    (hP : P = penalty (Module.finrank ℝ E) K)
    (hn : decay P < (N:ℝ)) (hq : 0 < q) (hc : 0 < c)
    (ha : a < b) (hb : b ≤ 0)
    (hi : ∀ y : M, radius F.S o a y ≤ 2*((2*P+1)*width a q a) →
      weight N a q c a ≤ F.S.scalar a y) :
    weight N a q c b ≤ F.S.scalar b o := by
  have hcont : ContinuousOn (fun r => F.S.scalar r o) (Iic (0:ℝ)) :=
    F.onPast.scalarCont.comp (f := fun r => (r,o))
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs,mem_univ _⟩)
  have hlim : Tendsto (fun r => F.S.scalar r o) (𝓝[<] b) (𝓝 (F.S.scalar b o)) :=
    (hcont b hb).tendsto.mono_left (nhdsWithin_mono _ (fun _ h => le_trans (le_of_lt h) hb))
  apply le_of_tendsto_of_tendsto ((weight_deriv N c hq ha.le).continuousAt.continuousWithinAt.tendsto)
    hlim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)] with t ht hat
  exact spread hr hk o hP hn hq hc (le_of_lt hat) (lt_of_lt_of_le ht hb) hi

/-- Quantitative persistence at a fixed point, including the terminal slice.
The power and constant are uniform in the point and both times. -/
theorem persistence (hr : Nonneg F) (hi : F.IsTypeI) :
    ∃ m : ℕ, 0 < m ∧ ∃ A > (0:ℝ), ∀ a b : ℝ, a < b → b ≤ 0 → ∀ x,
      ((1-a)*F.S.scalar a x)^m ≤ A*(1-a)*F.S.scalar b x := by
  obtain ⟨K,_,hk⟩ := cap_of_decay hi
  let P := penalty (Module.finrank ℝ E) K
  obtain ⟨N,hn⟩ := exists_nat_gt (decay P)
  obtain ⟨D,hD,h⟩ := initial hi hk (penalty_nn (Module.finrank ℝ E) K)
  refine ⟨2*N+1,by omega,2*(2*D^2)^N,by positivity,fun a b ha hb x => ?_⟩
  have ha' := ha.trans_le hb
  have hR : 0 ≤ F.S.scalar a x := (hr a ha'.le x).scalar
  rcases hR.eq_or_lt with e|e
  · rw [← e,mul_zero,zero_pow (by omega : 2*N+1 ≠ 0)]
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (hr b hb x).scalar
  obtain ⟨hd,hu⟩ := h a ha' x e
  have hp := (seed_bounds ha'.le e hd).1
  refine power ha.le hb e hd N (terminal hr hk x rfl hn hp (by positivity) ha hb ?_)
  intro y hy
  rw [weight,span,sub_self,add_zero,mul_div_cancel_right₀ _ (pow_ne_zero _ hp.ne')]
  exact hu y hy

end ScalarSpread
end AncientKRF
end

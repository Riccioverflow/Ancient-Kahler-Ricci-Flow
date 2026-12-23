import KRFRank.HeatComparison
import KRFRank.HeatDecay

/-! # Dimensional logarithmic Sobolev inequality under a positive Ricci lower bound -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Intrinsic
open DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp

namespace AncientKRF.EntropyRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {g : SmoothRiemannianMetric I M} {τ : ℝ}

attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
local notation "Smooth" => ContMDiff I 𝓘(ℝ,ℝ) ∞

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Elliptic.Regularity
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator.Hessian.Trace

variable {u : ℝ → M → ℝ} {t : ℝ}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "D₊" => RealTimeInterval.closedInfinite 0
local notation "dimR" => (Module.finrank ℝ E : ℝ)


variable {v : M → ℝ} {k : ℝ}

omit [CompactSpace M] in
theorem HeatDensity.lower_nonnegative (g : SmoothRiemannianMetric I M) (hk : 0 ≤ k)
    (hRic : ∀ x w, k * g.inner x w w ≤ ricciTensor g x w w) :
    ∀ x w, 0 ≤ ricciTensor g x w w := by
  intro x w
  refine le_trans (mul_nonneg hk ?_) (hRic x w)
  by_cases hw : w = 0
  · simp [hw]
  exact (g.pos x _ hw).le

theorem correction_affine {n r : ℝ} (hn : 0 < n) (hk : 0 < k) (hτ : 0 < τ)
    (hr : 0 ≤ r) :
    correction n k r ≤ τ * r + n/2 * (2*τ*k - 1 - Real.log (2*τ*k)) := by
  have hp : 0 < 2*τ*k := by positivity
  have hq : 0 < 1 + r / (n*k) := by positivity
  have h := Real.log_le_sub_one_of_pos (mul_pos hp hq)
  rw [Real.log_mul hp.ne' hq.ne'] at h
  unfold correction
  calc
    _ ≤ n/2 * ((2*τ*k)*(1 + r/(n*k)) - 1 - Real.log (2*τ*k)) :=
      mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)
    _ = _ := by field_simp; ring

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
theorem grad_fisher_square (g : SmoothRiemannianMetric I M) (hv : Smooth v) (hp : ∀ x, 0 < v x)
    (x : M) :
    v x ^ 2 * gradSq g (fun y => Real.log (v y ^ 2)) x = 4 * gradSq g v x := by
  have hx := hp x
  have he : gradientFun g (fun y => Real.log (v y ^ 2)) x =
      (2 / v x) • gradientFun g v x := by
    simp only [sq]
    rw [gradientFun_log g (f := fun y => v y * v y) ((hv.mul hv).mdifferentiable (by simp) x) (mul_pos hx hx),
      gradientFun_mul_self g (hv.mdifferentiable (by simp) x),smul_smul]
    congr 1
    field_simp
  unfold gradSq
  rw [he]
  simp only [map_smul,smul_apply,smul_eq_mul]
  field_simp
  ring

variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]

theorem log_sobolev (hv : Smooth v) (hp : ∀ x, 0 < v x)
    (hm : (∫ x, v x ∂μg g) = 1) (hk : 0 < k)
    (hRic : ∀ x w, k * g.inner x w w ≤ ricciTensor g x w w) :
    relative g v ≤ correction dimR k (fisher g v) := by
  by_contra! hlt
  obtain ⟨s,hs,he⟩ := runHeat_decay hv hp hm
    (HeatDensity.lower_nonnegative g hk.le hRic) (sub_pos.mpr hlt)
  have hl := (runHeat_solution hv hp hm).comparison hk hRic hs
  rw [runHeat_zero] at hl
  exact he.not_ge hl

theorem log_sobolev_square (hv : Smooth v) (hp : ∀ x, 0 < v x)
    (hm : (∫ x, v x ^ 2 ∂μg g) = 1) (hk : 0 < k) (hτ : 0 < τ)
    (hRic : ∀ x w, k * g.inner x w w ≤ ricciTensor g x w w) :
    relative g (fun x => v x ^ 2) ≤
      τ * (∫ x, 4 * gradSq g v x ∂μg g) + dimR/2 * (2*τ*k - 1 - Real.log (2*τ*k)) := by
  have hn : 0 < dimR := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
  have hv2 : Smooth (fun x => v x ^ 2) := by simp only [sq]; exact hv.mul hv
  have hl := log_sobolev hv2 (fun x => pow_pos (hp x) 2) hm hk hRic
  have hsq : fisher g (fun x => v x ^ 2) = ∫ x, 4 * gradSq g v x ∂μg g :=
    integral_congr_ae (Eventually.of_forall (grad_fisher_square g hv hp))
  rw [hsq] at hl
  exact hl.trans (correction_affine hn hk hτ
    (integral_nonneg fun x => mul_nonneg (by norm_num) (gradSq_nonneg g v x)))


end AncientKRF.EntropyRigidity
end

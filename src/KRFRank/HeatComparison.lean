import KRFRank.HeatFisher

/-! # Monotonicity of the dimensional logarithmic Sobolev deficit along heat -/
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


def correction (n k r : ℝ) : ℝ := n/2 * Real.log (1 + r/(n*k))

theorem correction_nonneg {n k r : ℝ} (hn : 0 < n) (hk : 0 < k) (hr : 0 ≤ r) :
    0 ≤ correction n k r :=
  mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))

theorem correction_bound {n k r A : ℝ} (hn : 0 < n) (hk : 0 < k) (hr : 0 ≤ r)
    (ha : A ≤ -(2 / n) * r^2 - 2 * k * r) :
    0 ≤ -r - n/2 * ((A / (n*k)) / (1 + r/(n*k))) := by
  have hpos : 0 < 1 + r/(n*k) := by positivity
  have he : n/2 * ((A / (n*k)) / (1 + r/(n*k))) = n * A / (2*(n*k + r)) := by
    field_simp
  rw [he,sub_nonneg,div_le_iff₀ (by positivity)]
  calc
    _ ≤ n * (-(2/n)*r^2 - 2*k*r) := mul_le_mul_of_nonneg_left ha hn.le
    _ = _ := by field_simp; ring

variable [NeZero (Module.finrank ℝ E)] [Nonempty M] {k : ℝ}

theorem HeatDensity.comparison (h : HeatDensity g u) (hk : 0 < k)
    (hRic : ∀ x v, k * g.inner x v v ≤ ricciTensor g x v v) {T : ℝ} (hT : 0 < T) :
    relative g (u 0) - correction dimR k (fisher g (u 0)) ≤ relative g (u T) := by
  have hn : 0 < dimR := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
  let f (s : ℝ) := relative g (u s) - correction dimR k (fisher g (u s))
  have hp (s : ℝ) (hs : 0 ≤ s) : 0 < 1 + fisher g (u s)/(dimR*k) := by
    have := h.fisher_nonneg hs
    positivity
  have hc : ContinuousOn f (Icc 0 T) :=
    (h.relative_cont hT).sub (continuousOn_const.mul
      ((continuousOn_const.add ((h.fisher_cont hT).div_const _)).log
        (fun s hs => (hp s hs.1).ne')))
  have hd (s : ℝ) (hs : s ∈ interior (Icc 0 T)) : ∃ a : ℝ, HasDerivAt f a s ∧ 0 ≤ a := by
    rw [interior_Icc] at hs
    obtain ⟨A,ha,he⟩ := h.fisher_deriv hRic hs.1
    have hl := (((ha.div_const (dimR*k)).const_add 1).log (hp s hs.1.le).ne').const_mul (dimR/2)
    exact ⟨_,(h.relative_deriv hs.1).sub hl,
      correction_bound hn hk (h.fisher_nonneg hs.1.le) he⟩
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    (fun s hs => (hd s hs).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).choose_spec.1.deriv.symm ▸ (hd s hs).choose_spec.2)
  exact (hm ⟨le_rfl,hT.le⟩ ⟨hT.le,le_rfl⟩ hT.le).trans
    (sub_le_self _ (correction_nonneg hn hk (h.fisher_nonneg hT.le)))


end AncientKRF.EntropyRigidity
end

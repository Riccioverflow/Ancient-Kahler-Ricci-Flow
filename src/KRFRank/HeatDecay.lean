import KRFRank.HeatDistance

/-! # Small relative entropy at late heat times -/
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


theorem HeatDensity.relative_le_log [Nonempty M] (h : HeatDensity g u) {a b C : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : ∀ x y, u a x ≤ C * u b y) :
    relative g (u a) ≤ Real.log C := by
  let : IsFiniteMeasure (μg g) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hp := surfaceArea_pos g
  have hu := (h.slice a ha).continuous
  have hv := (h.slice b hb).continuous
  have he (x : M) : u a x * surfaceArea g ≤ C := by
    have hx := integral_mono (μ := μg g) (integrable_const (u a x))
      ((int_of_cont g hv).const_mul C) (hle x)
    rw [integral_const,smul_eq_mul,integral_const_mul,h.mass b hb,mul_one,mul_comm] at hx
    exact hx
  have hi : Integrable (fun x => u a x * Real.log (u a x * surfaceArea g)) (μg g) :=
    int_of_cont g (hu.mul ((hu.mul continuous_const).log
      (fun x => (mul_pos (h.pos a ha x) hp).ne')))
  refine (integral_mono hi ((int_of_cont g hu).mul_const (Real.log C)) ?_).trans_eq ?_
  · exact fun x => mul_le_mul_of_nonneg_left
      (Real.log_le_log (mul_pos (h.pos a ha x) hp) (he x)) (h.pos a ha x).le
  rw [integral_mul_const,h.mass a ha,one_mul]

theorem heat_factor {r n : ℝ} (D : ℝ) (hn : 0 ≤ n) (hr : 0 < r) :
    Real.log (((r^2 + r) / r^2) ^ (n/2) * Real.exp (D^2 / (4 * (r^2 + r - r^2)))) ≤
      (n/2 + D^2/4) / r := by
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,
    Real.log_rpow (by positivity)]
  refine (add_le_add (b := n/2 * ((r^2+r)/r^2 - 1)) ?_ le_rfl).trans_eq ?_
  · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity))
      (by positivity)
  rw [add_sub_cancel_left]
  field_simp
  ring

theorem runHeat_decay [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] {v : M → ℝ}
    (hv : Smooth v) (hp : ∀ x, 0 < v x) (hm : (∫ x, v x ∂μg g) = 1)
    (hRic : ∀ x w, 0 ≤ ricciTensor g x w w) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ relative g (runHeat g hv t) < ε := by
  obtain ⟨D,hd⟩ := runHeat_harnack hv hp hm hRic
  let A := dimR/2 + D^2/4
  have ha : 0 ≤ A := by unfold A; positivity
  let r := A / ε + 1
  have hr : 0 < r := by unfold r; positivity
  have hs := runHeat_solution hv hp hm
  have he := hd (r^2) (r^2+r) (by positivity) (by linarith)
  refine ⟨r^2,by positivity,(hs.relative_le_log (by positivity) (by positivity) he).trans_lt
    ((heat_factor D (by positivity) hr).trans_lt ?_)⟩
  change A / r < ε
  rw [div_lt_iff₀ hr,mul_comm,← div_lt_iff₀ hε]
  exact lt_add_one _


end AncientKRF.EntropyRigidity
end

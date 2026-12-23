import KRFRank.HeatVariance
import KRFRank.HeatRelative

/-! # Dimensional decay inequality for Fisher information -/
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


variable [NeZero (Module.finrank ℝ E)] {k : ℝ}

theorem HeatDensity.fisher_deriv (h : HeatDensity g u)
    (hRic : ∀ x v, k * g.inner x v v ≤ ricciTensor g x v v) (ht : 0 < t) :
    ∃ A : ℝ, HasDerivAt (fun s => fisher g (u s)) A t ∧
      A ≤ -(2 / dimR) * fisher g (u t)^2 - 2 * k * fisher g (u t) := by
  obtain ⟨hd,hc⟩ := integral_time g (fun s x => u s x * Q g u s x)
    (h.regular.mul h.Q_joint) ht
  refine ⟨_, hd.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [Ioi_mem_nhds ht] with s hs using h.fisher_Q hs
  obtain ⟨ha,hz⟩ := diffusion_integral g (h.slice t ht.le) (h.Q_smooth t ht)
  have hb : Integrable (fun x => u t x * Q g u t x ^ 2) (μg g) :=
    int_of_cont g ((h.slice t ht.le).continuous.mul ((h.Q_smooth t ht).continuous.pow 2))
  have hp := pairing_int g (h.slice t ht.le) (h.log_smooth t ht.le)
  have hab : Integrable (fun x => diffusion g (h.slice t ht.le) (h.Q_smooth t ht) x -
      (2 / dimR) * (u t x * Q g u t x ^ 2)) (μg g) := ha.sub (hb.const_mul _)
  have hle := integral_mono (int_of_cont g hc) (hab.sub (hp.const_mul (2*k)))
    (h.uQ_evolution hRic ht)
  simp only [Pi.sub_apply] at hle
  rw [integral_sub hab (hp.const_mul _),integral_sub ha (hb.const_mul _),
    integral_const_mul,integral_const_mul,hz,← h.fisher_pairing ht.le,zero_sub,← neg_mul] at hle
  exact hle.trans (sub_le_sub (mul_le_mul_of_nonpos_left (h.variance ht) (neg_nonpos.mpr (by positivity))) le_rfl)


end AncientKRF.EntropyRigidity
end

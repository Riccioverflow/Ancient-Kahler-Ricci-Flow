import KRFRank.HeatGreen
import KRFRank.HeatIntegral

/-! # A positive Ricci lower bound in the Li-Yau evolution -/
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

theorem HeatDensity.Q_evolution (h : HeatDensity g u)
    (hRic : ∀ x v, k * g.inner x v v ≤ ricciTensor g x v v) (ht : 0 < t) (x : M) :
    deriv (fun s => Q g u s x) t - ΔG g ⟨Q g u t,h.Q_smooth t ht⟩ x ≤
      2 * pairing g (logDensity u t) (Q g u t) x - (2 / dimR) * Q g u t x ^ 2 -
        2 * k * gradSq g (logDensity u t) x := by
  have hn : 0 < dimR := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
  have hi : deriv (fun s => Q g u s x) t - ΔG g ⟨Q g u t,h.Q_smooth t ht⟩ x =
      2 * pairing g (logDensity u t) (Q g u t) x -
        2 * chartHessFrobeniusSq g (logDensity u t) x -
        2 * ricciTensor g x (gradientFun g (logDensity u t) x)
          (gradientFun g (logDensity u t) x) :=
    liYauQuantity_evolution_identity (D := D₊) g u h.regular h.slice h.log_smooth
      h.pos h.equation h.Q_smooth ht x
  have hs : Q g u t x ^ 2 / dimR ≤ chartHessFrobeniusSq g (logDensity u t) x := by
    rw [h.Q_eq ht,neg_sq,div_le_iff₀ hn,mul_comm]
    exact laplacian_sq_le_dim_mul_hessianFrobeniusSq_of_boundaryless g
      (h.log_smooth t ht.le) x
  have hb : 2 / dimR * Q g u t x ^ 2 ≤ 2 * chartHessFrobeniusSq g (logDensity u t) x := by
    convert mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2) using 1
    ring
  rw [hi]
  exact sub_le_sub (sub_le_sub_left hb _) (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hRic x _) (by norm_num))

def diffusion (g : SmoothRiemannianMetric I M) {v w : M → ℝ}
    (hv : Smooth v) (hw : Smooth w) (x : M) : ℝ :=
  v x * ΔG g ⟨w,hw⟩ x + w x * ΔG g ⟨v,hv⟩ x + 2 * pairing g v w x

theorem HeatDensity.uQ_evolution (h : HeatDensity g u)
    (hRic : ∀ x v, k * g.inner x v v ≤ ricciTensor g x v v) (ht : 0 < t) (x : M) :
    deriv (fun s => u s x * Q g u s x) t ≤
      diffusion g (h.slice t ht.le) (h.Q_smooth t ht) x -
        (2 / dimR) * (u t x * Q g u t x ^ 2) -
        2 * k * pairing g (u t) (logDensity u t) x := by
  have hq := time_slice_differentiable (f := Q g u) h.Q_joint ht x
  refine le_trans (le_of_eq ((h.equation t ht x).mul hq.hasDerivAt).deriv) ?_
  rw [diffusion,
    ← h.pairing_log ht.le (Q g u t),← h.pairing_log ht.le (logDensity u t)]
  have hb := mul_le_mul_of_nonneg_left (h.Q_evolution hRic ht x) (h.pos t ht.le x).le
  change _ ≤ _ - 2 * k * (u t x * gradSq g (logDensity u t) x)
  linarith only [hb]


end AncientKRF.EntropyRigidity
end

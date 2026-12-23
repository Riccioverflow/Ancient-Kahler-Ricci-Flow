import KRFRank.HeatDensity
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities

/-! # Green identities for the integrals in the heat estimates -/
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


open DifferentialGeometry.Analysis.Integration.DivergenceTheorem

variable {v w : M → ℝ}

def pairing (g : SmoothRiemannianMetric I M) (v w : M → ℝ) (x : M) : ℝ :=
  g.inner x (gradientFun g v x) (gradientFun g w x)

theorem pairing_int (g : SmoothRiemannianMetric I M) (hv : Smooth v) (hw : Smooth w) :
    Integrable (pairing g v w) (μg g) := by
  apply int_of_cont
  exact (TangentBundle.continuous_g_inner_of_smooth_sections g
    (gradG g ⟨v,hv⟩) (gradG g ⟨w,hw⟩)).congr (fun _ => rfl)

theorem pairing_green (g : SmoothRiemannianMetric I M) (hv : Smooth v) (hw : Smooth w) :
    (∫ x, pairing g v w x ∂μg g) = - ∫ x, v x * ΔG g ⟨w,hw⟩ x ∂μg g :=
  Green.green_first_integral_inner_grad_eq_neg_integral_smul_laplacian g hv hw
    (HasCompactSupport.of_compactSpace w)

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
theorem pairing_symm (g : SmoothRiemannianMetric I M) (v w : M → ℝ) :
    pairing g v w = pairing g w v := funext fun x => g.symm x _ _

theorem delta_int (g : SmoothRiemannianMetric I M) (hv : Smooth v) :
    Integrable (ΔG g ⟨v,hv⟩) (μg g) :=
  int_of_cont g (Δ_g_contMDiff g ⟨v,hv⟩).continuous

theorem delta_zero (g : SmoothRiemannianMetric I M) (hv : Smooth v) :
    (∫ x, ΔG g ⟨v,hv⟩ x ∂μg g) = 0 :=
  Global.integral_divergence_eq_zero_of_compact g (gradG g ⟨v,hv⟩)

theorem HeatDensity.pairing_log (h : HeatDensity g u) (ht : 0 ≤ t) (w : M → ℝ) (x : M) :
    u t x * pairing g (logDensity u t) w x = pairing g (u t) w x := by
  have hpos := h.pos t ht x
  unfold pairing logDensity
  rw [gradientFun_log g ((h.slice t ht).mdifferentiable (by simp) x) hpos,
    map_smul]
  change u t x * ((u t x)⁻¹ * _) = _
  rw [← mul_assoc,mul_inv_cancel₀ hpos.ne',one_mul]
  rfl

theorem HeatDensity.fisher_pairing (h : HeatDensity g u) (ht : 0 ≤ t) :
    fisher g (u t) = ∫ x, pairing g (u t) (logDensity u t) x ∂μg g :=
  integral_congr_ae (Eventually.of_forall (h.pairing_log ht (logDensity u t)))

theorem HeatDensity.fisher_Q (h : HeatDensity g u) (ht : 0 < t) :
    fisher g (u t) = ∫ x, u t x * Q g u t x ∂μg g := by
  rw [h.fisher_pairing ht.le,pairing_green g (h.slice t ht.le) (h.log_smooth t ht.le),
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [h.Q_eq ht,mul_neg]


end AncientKRF.EntropyRigidity
end

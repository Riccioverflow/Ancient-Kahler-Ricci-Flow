import KRFRank.HeatEvolution

/-! # Spatial integral of the diffusion terms and the variance bound -/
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


variable {v w : M → ℝ}

theorem diffusion_integral (g : SmoothRiemannianMetric I M) (hv : Smooth v) (hw : Smooth w) :
    Integrable (diffusion g hv hw) (μg g) ∧ (∫ x, diffusion g hv hw x ∂μg g) = 0 := by
  have ha : Integrable (fun x => v x * ΔG g ⟨w,hw⟩ x) (μg g) :=
    int_of_cont g (hv.continuous.mul (Δ_g_contMDiff g ⟨_,hw⟩).continuous)
  have hb : Integrable (fun x => w x * ΔG g ⟨v,hv⟩ x) (μg g) :=
    int_of_cont g (hw.continuous.mul (Δ_g_contMDiff g ⟨_,hv⟩).continuous)
  have hc := (pairing_int g hv hw).const_mul (2:ℝ)
  refine ⟨(ha.add hb).add hc,?_⟩
  have h₁ := pairing_green g hv hw
  have h₂ := pairing_green g hw hv
  rw [pairing_symm g w] at h₂
  have hab : Integrable (fun x => v x * ΔG g ⟨w,hw⟩ x + w x * ΔG g ⟨v,hv⟩ x) (μg g) :=
    ha.add hb
  unfold diffusion
  rw [integral_add hab hc,integral_add ha hb,integral_const_mul]
  linarith

theorem HeatDensity.variance (h : HeatDensity g u) (ht : 0 < t) :
    fisher g (u t) ^ 2 ≤ ∫ x, u t x * Q g u t x ^ 2 ∂μg g := by
  let a := fisher g (u t)
  have hu := (h.slice t ht.le).continuous
  have hq := (h.Q_smooth t ht).continuous
  have hi := int_of_cont g hu
  have hj : Integrable (fun x => u t x * Q g u t x) (μg g) := int_of_cont g (hu.mul hq)
  have hk : Integrable (fun x => u t x * Q g u t x ^ 2) (μg g) :=
    int_of_cont g (hu.mul (hq.pow 2))
  have hvar : (0:ℝ) ≤ ∫ x, u t x * Q g u t x ^ 2 - (2*a) * (u t x * Q g u t x) +
      a^2 * u t x ∂μg g := by
    apply integral_nonneg
    intro x
    change 0 ≤ u t x * Q g u t x ^ 2 - (2*a) * (u t x * Q g u t x) + a^2 * u t x
    convert mul_nonneg (h.pos t ht.le x).le (sq_nonneg (Q g u t x - a)) using 1
    ring
  have hkj : Integrable (fun x => u t x * Q g u t x ^ 2 - (2*a) * (u t x * Q g u t x))
      (μg g) := hk.sub (hj.const_mul _)
  rw [integral_add hkj (hi.const_mul _),
    integral_sub hk (hj.const_mul _),integral_const_mul,integral_const_mul,
    h.mass t ht.le,← h.fisher_Q ht] at hvar
  dsimp [a] at hvar
  linarith only [hvar]


end AncientKRF.EntropyRigidity
end

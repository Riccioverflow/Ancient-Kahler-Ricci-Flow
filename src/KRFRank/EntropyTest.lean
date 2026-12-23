import KRFRank.HodgeIndex
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.Monotonicity

/-! # Perelman's smooth entropy infimum and positive scalar test functions -/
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
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {g : SmoothRiemannianMetric I M} {τ : ℝ}

attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
local notation "Smooth" => ContMDiff I 𝓘(ℝ,ℝ) ∞

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


def gradSq (g : SmoothRiemannianMetric I M) (v : M → ℝ) (x : M) : ℝ :=
  g.inner x (gradientFun g v x) (gradientFun g v x)

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] in
theorem gradSq_nonneg (g : SmoothRiemannianMetric I M) (v : M → ℝ) (x : M) :
    0 ≤ gradSq g v x := by
  unfold gradSq
  by_cases h : gradientFun g v x = 0
  · rw [h]; simp
  exact (g.pos x _ h).le

omit [CompleteSpace E] [CompactSpace M] [T2Space M] in
theorem gradSq_cont (g : SmoothRiemannianMetric I M) {v : M → ℝ} (hv : Smooth v) :
    Continuous (gradSq g v) := by
  have h := TangentBundle.continuous_g_inner_of_smooth_sections g
    (gradG g ⟨v,hv⟩) (gradG g ⟨v,hv⟩)
  exact h.congr (fun _ => rfl)

omit [CompleteSpace E] [I.Boundaryless] in
theorem int_of_cont (g : SmoothRiemannianMetric I M) {v : M → ℝ} (hv : Continuous v) :
    Integrable v (μg g) := by
  let : IsFiniteMeasure (μg g) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  exact hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def shift (n : ℕ) (τ : ℝ) : ℝ := (n:ℝ)/2 * Real.log (4 * Real.pi * τ) + n

def cost (g : SmoothRiemannianMetric I M) (τ : ℝ) (v : M → ℝ) : ℝ :=
  (∫ x, 4*τ * gradSq g v x + τ * metricScalarAt g x * (v x)^2 -
    (v x)^2 * Real.log ((v x)^2) ∂μg g) - shift (Module.finrank ℝ E) τ

def ceiling (g : SmoothRiemannianMetric I M) (τ : ℝ) : ℝ :=
  τ * meanScalarCurvature g + Real.log (surfaceArea g) - shift (Module.finrank ℝ E) τ

def smoothTest (g : SmoothRiemannianMetric I M) {v : M → ℝ}
    (hv : Smooth v) (hp : ∀ x, 0 < v x) (hm : (∫ x, v x ^ 2 ∂μg g) = 1) :
    EntropyTest g where
  value := v
  gradient := fun x => gradFun g v x
  value_memLp := (MemW1pIntrinsicLp_of_contMDiff g 2 hv).1
  weak_gradient := hasWeakRiemannianGradLp_gradFun_of_contMDiff hv
  gradient_memLp := DifferentialGeometry.Analysis.Sobolev.Equivalence.memLp_g_norm_gradFun_smooth g 2 hv
  nonnegative := Eventually.of_forall fun x => (hp x).le
  normalized := hm

theorem entropy_cost (w : EntropyTest g) (hw : Smooth w.value) :
    entropyValue g τ w = cost g τ w.value := by
  let : IsFiniteMeasure (μg g) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have ha : (fun x : M => (w.gradient x : TangentSpace I x)) =ᵐ[μg g]
      (fun x => gradFun g w.value x) :=
    HasWeakRiemannianGradLp.ae_eq (g := g) (u := w.value)
      (G := fun x => (w.gradient x : TangentSpace I x)) (G' := fun x => gradFun g w.value x)
      w.weak_gradient (hasWeakRiemannianGradLp_gradFun_of_contMDiff hw)
      (w.gradient_memLp.mono_exponent (by norm_num))
      ((DifferentialGeometry.Analysis.Sobolev.Equivalence.memLp_g_norm_gradFun_smooth g 2 hw).mono_exponent
        (by norm_num))
  rw [entropyValue,cost,shift,sub_sub]
  congr 1
  apply integral_congr_ae
  filter_upwards [ha] with x hx
  change w.gradient x = _ at hx
  rw [hx]
  rfl

theorem mu_le_cost {v : M → ℝ} (hv : Smooth v) (hp : ∀ x, 0 < v x)
    (hm : (∫ x, v x ^ 2 ∂μg g) = 1) : muSmooth g τ ≤ (cost g τ v : EReal) := by
  let w := smoothTest g hv hp hm
  refine iInf_le_of_le w (iInf_le_of_le hv (iInf_le_of_le hp ?_))
  rw [entropy_cost w hv]
  exact le_rfl

theorem le_mu {C : ℝ} (h : ∀ v : M → ℝ, Smooth v → (∀ x, 0 < v x) →
    (∫ x, v x ^ 2 ∂μg g) = 1 → C ≤ cost g τ v) : (C : EReal) ≤ muSmooth g τ := by
  refine le_iInf fun w => le_iInf fun hw => le_iInf fun hp => ?_
  rw [entropy_cost w hw,EReal.coe_le_coe_iff]
  exact h w.value hw hp w.normalized

end AncientKRF.EntropyRigidity
end

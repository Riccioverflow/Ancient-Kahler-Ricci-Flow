import KRFRank.HeatConstruction
import DifferentialGeometry.Analysis.Parabolic.Harnack.LiYauHarnack

/-! # A uniform two-time estimate for the probability heat flow -/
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


open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Exponential

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] {v : M → ℝ}

theorem runHeat_harnack (hv : Smooth v) (hp : ∀ x, 0 < v x)
    (hm : (∫ x, v x ∂μg g) = 1) (hRic : ∀ x w, 0 ≤ ricciTensor g x w w) :
    ∃ D : ℝ, ∀ a b : ℝ, 0 < a → a < b → ∀ x y : M,
      runHeat g hv a x ≤ (b/a) ^ (dimR / 2) * Real.exp (D^2 / (4 * (b-a))) *
        runHeat g hv b y := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x z w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := inferInstance
  have hE : IsMetricNorm (I := I) g := fun z r =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm g z r
  have hc : Continuous (fun p : M × M => riemannianEDist I p.1 p.2) :=
    continuous_fst.edist continuous_snd
  obtain ⟨p,_,hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  refine ⟨(riemannianEDist I p.1 p.2).toReal,?_⟩
  intro a b ha hab x y
  have hb := ha.trans hab
  have hT : 0 < b+1 := by linarith
  have hs := runHeat_solution hv hp hm
  have he := heat_solution_harnack_of_nonnegative_ricci_on g hE hRic
    (RealTimeInterval.closed 0 (b+1) hT.le) (runHeat g hv)
    (scalarHeatFlow_isHeatOnStationary_smoothInitial g ⟨v,hv⟩ hT.le)
    (hs.joint _ hT) (fun s h => hs.pos s h.1) ha hab
    (fun _ h => ⟨ha.trans_le h.1,h.2.trans_lt (by linarith)⟩)
    (fun _ h => ⟨h.1,h.2.trans (by linarith)⟩)
    (fun _ h => ⟨h.1,h.2.trans (by linarith)⟩) x y
  have hD : (riemannianEDist I x y).toReal ≤ (riemannianEDist I p.1 p.2).toReal :=
    ENNReal.toReal_mono (riemannianEDist_ne_top (I := I) _ _) (hmax (mem_univ (x,y)))
  refine he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    (hs.pos b hb.le y).le)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ENNReal.toReal_nonneg hD _)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hab.le))


end AncientKRF.EntropyRigidity
end

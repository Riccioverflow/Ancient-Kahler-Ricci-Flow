import KRFRank.FormParallel
import KRFRank.PrimitiveIntegral

/-! # Parallel Ricci representative and the constant scalar curvature case in all dimensions -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology
local notation "TF" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)


open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
local notation "Fn" => C^∞⟮I,M;ℝ⟯


variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2} {c d : ℝ}

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {ρ : Fin (Module.finrank ℝ E) → ℝ}

open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open EntropyRigidity
attribute [local instance] primitiveMeas primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
variable [CompactSpace M] [NeZero (Module.finrank ℝ E)]

open DifferentialGeometry.Analysis.Elliptic
open MetricCompatibility.Tensor

omit [CompactSpace M] [BoundarylessManifold I M] in
theorem primitive_trace_general (hk : IsKahler g J) (f : Fn) (x : M)
    (hf : ΔG g f x = metricScalarAt g x - c) :
    metricTracePair0SAt g (primitiveField hk f (4*c/(Rk:ℝ)) x) = 0 := by
  have ht : metricTracePair0SAt g (turnField hk (HessField g f) x) = ΔG g f x :=
    (metricTracePair0SAt_tensor0SPullbackCLE g g (hk.linearEquiv x)
      (hk.orthogonal x) (HessField g f x)).trans (hess_trace g f x)
  have hd : (Rk:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Rk
  rw [primitiveField_apply,primitiveRic,metricTracePair0SAt_sub,metricTracePair0SAt_sub,
    metricTracePair0SAt_smul,metricTracePair0SAt_add,ht,hess_trace,metricTracePair0SAt_smul,
    metricTracePair0SAt_metric,← metricScalarAt_def,hf]
  field_simp
  ring

theorem parallel_primitive (hk : IsKahler g J) (hb : ∀ x, BKAt g J x)
    (f : Fn) (hf : ∀ x, ΔG g f x = metricScalarAt g x - c) :
    ∀ x, metricNabla0S g (primitiveField hk f (4*c/(Rk:ℝ))) x = 0 := by
  have hc : RiemannianMetricComplete g := by constructor; infer_instance
  exact (primitive_form_closed hk hc f _).parallel hk hb
    (primitive_symm hk f _) (primitive_turn hk f _)
    (fun x => primitive_trace_general hk f x (hf x))

theorem parallel_representative [ConnectedSpace M] (hk : IsKahler g J) (hb : ∀ x, BKAt g J x) :
    ∃ f : Fn, (∀ x, ΔG g f x = metricScalarAt g x - meanScalarCurvature g) ∧
      ∀ x, metricNabla0S g (primitiveField hk f (4 * meanScalarCurvature g / (Rk:ℝ))) x = 0 := by
  obtain ⟨u,_,hu⟩ := exists_mean_zero_smooth_poisson_scalar_sub_mean g
  let f : Fn := ⟨fun x => -u x,u.contMDiff.neg⟩
  have hf (x) : ΔG g f x = metricScalarAt g x - meanScalarCurvature g :=
    (Δ_g_neg g (x := x) u.contMDiff).trans ((congrArg Neg.neg (hu x)).trans (neg_sub _ _))
  exact ⟨f,hf,parallel_primitive hk hb f hf⟩

theorem parallel_ricci_of_constant_scalar (hk : IsKahler g J) (hb : ∀ x, BKAt g J x)
    (hr : ∀ x, metricScalarAt g x = c) : ∀ x, metricNabla0S g (metricRicci g) x = 0 := by
  have hc : RiemannianMetricComplete g := by constructor; infer_instance
  have hh : FormClosed g J (metricRicci g) := by
    intro x a u
    have he := dRic_closed hk hc x a u
    refine ⟨he,?_⟩
    rw [dRic_symmetric g x u u a,dRic_symmetric g x (J x u) (J x u) a] at he
    exact he
  apply hh.parallel hk hb (c := c)
  · intro x a b
    simp only [metricRicci_apply,metricRicciAt_apply_eq_ricciTensor,ricciTensor_symm g x a b]
  · intro x a b
    simp only [metricRicci_apply,metricRicciAt_apply_eq_ricciTensor,hk.ricci_J]
  exact fun x => (metricScalarAt_def g x).symm.trans (hr x)

end AncientKRF.TwoPlanes
end

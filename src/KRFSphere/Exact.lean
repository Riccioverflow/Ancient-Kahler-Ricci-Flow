import KRFSphere.DualTrace
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Obstruction to exact taming forms on compact Kähler manifolds -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

namespace AncientKRF.Sphere
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M} {J : TangentJ I M}
local notation "N" => Module.finrank ℝ E

open DifferentialGeometry.Analysis.Integration.DivergenceTheorem

theorem no_exact_taming [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
    [SigmaCompactSpace M] [Nonempty M] [CompactSpace M]
    (hk : IsKahler g J) (α : DifferentialForm I M 1) :
    ¬ ∀ x v, v ≠ 0 → 0 < exteriorDerivative α x ![v,J x v] := by
  intro hp
  obtain ⟨Z,hZ⟩ := exact_divergence hk α hp
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hc : Continuous (fun x => -divergenceG g Z x) :=
    (Local.divergence_g_contMDiff g Z).continuous.neg
  have hi : Integrable (fun x => -divergenceG g Z x) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : Function.support (fun x => -divergenceG g Z x) = univ :=
    eq_univ_of_forall fun x => (neg_pos.mpr (hZ x)).ne'
  have hu := (integral_pos_iff_support_of_nonneg
    (fun x => (neg_pos.mpr (hZ x)).le) hi).mpr
    (by rw [hs]; exact isOpen_univ.measure_pos μ univ_nonempty)
  have hz : ∫ x, divergenceG g Z x ∂μ = 0 := Global.integral_divergence_eq_zero_of_compact g Z
  rw [integral_neg,hz,neg_zero] at hu
  exact (lt_irrefl _ hu)

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace D Y] [IsManifold 𝓘(ℝ,D) ∞ Y]

theorem no_exact_pullback [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
    [SigmaCompactSpace M] [Nonempty M] [CompactSpace M]
    (hk : IsKahler g J) {f : M → Y} (hf : ContMDiff I 𝓘(ℝ,D) ∞ f)
    (α : DifferentialForm 𝓘(ℝ,D) Y 1) :
    ¬ ∀ x v, v ≠ 0 → 0 < exteriorDerivative α (f x)
      ![mfderiv I 𝓘(ℝ,D) f x v,mfderiv I 𝓘(ℝ,D) f x (J x v)] := by
  intro hp
  apply no_exact_taming hk (pullback f hf α)
  intro x v hv
  rw [← exteriorDerivative_pullback,pullback_apply]
  change 0 < exteriorDerivative α (f x) (fun i => mfderiv I 𝓘(ℝ,D) f x (![v,J x v] i))
  rw [show (fun i => mfderiv I 𝓘(ℝ,D) f x (![v,J x v] i)) =
    ![mfderiv I 𝓘(ℝ,D) f x v,mfderiv I 𝓘(ℝ,D) f x (J x v)] by funext i; fin_cases i <;> rfl]
  exact hp x v hv

end AncientKRF.Sphere
end

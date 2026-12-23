import KRFSphere.DualTrace
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # A nonnegative exact trace on a compact Kähler manifold vanishes -/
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

theorem exact_trace_zero [I.Boundaryless] [SigmaCompactSpace M] [CompactSpace M]
    (hk : IsKahler g J) (α : DifferentialForm I M 1)
    (hn : ∀ x v, 0 ≤ exteriorDerivative α x ![v,J x v]) (x : M) (i : Fin N) :
    exteriorDerivative α x ![smoothOrthoFrameBasis g x i,J x (smoothOrthoFrameBasis g x i)] = 0 := by
  obtain ⟨Z,hZ⟩ := exact_trace hk α
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hc : Continuous (fun x => -divergenceG g Z x) :=
    (Local.divergence_g_contMDiff g Z).continuous.neg
  have hi : Integrable (fun x => -divergenceG g Z x) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp : 0 ≤ (fun y => -divergenceG g Z y) := by
    intro y
    have hs := Finset.sum_nonneg (s := Finset.univ)
      (fun j _ => hn y (smoothOrthoFrameBasis g y j))
    rw [← hZ y] at hs
    change 0 ≤ -divergenceG g Z y
    linarith
  have he : (fun y => -divergenceG g Z y) =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg hp hi).mp
    rw [integral_neg,Global.integral_divergence_eq_zero_of_compact g Z,neg_zero]
  have h0 : -divergenceG g Z x = 0 :=
    congrFun ((hc.ae_eq_iff_eq μ continuous_zero).mp he) x
  have hs := hZ x
  rw [neg_eq_zero.mp h0,zero_add,neg_zero] at hs
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => hn x (smoothOrthoFrameBasis g x j))).mp hs.symm i (Finset.mem_univ _)

end AncientKRF.Sphere
end

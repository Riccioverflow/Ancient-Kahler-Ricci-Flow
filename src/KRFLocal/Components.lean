import KRFLocal.Sections

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Harnack.Local
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family
variable {P : Type*} [TopologicalSpace P] {z : P} {b : P → M} {τ : P → ℝ}

variable [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
theorem metric_section (h : EternalKappaSolution S J κ)
    (hτ : Continuous τ) (hb : Continuous b) (z : P) (V W : VF I M) :
    ContinuousAt (fun q => ip (S.metric (τ q)) (b q) (V (b q)) (W (b q))) z := by
  have c := along_two h.solution.smoothMetric.metricTensor_cont hτ hb (z := z) univ_mem V W
  simp only [MetricCompatibility.Tensor.metricTensorField_apply] at c
  exact c

omit [BoundarylessManifold I M] in
theorem k_section (h : EternalKappaSolution S J κ)
    (hτ : Continuous τ) (hb : Continuous b) (z : P) (U V W X : VF I M) :
    ContinuousAt (fun q => kForm (S.metric (τ q)) (b q)
      (U (b q)) (V (b q)) (W (b q)) (X (b q))) z := by
  have c := along_four h.solution.rm04Cont hτ hb (z := z) univ_mem U V W X
  simp only [kForm_eval,paperRm]
  exact c.neg

omit [BoundarylessManifold I M] in
theorem p_section (h : EternalKappaSolution S J κ)
    (hτ : Continuous τ) (hb : Continuous b) (z : P) (U V W : VF I M) :
    ContinuousAt (fun q => pForm (S.metric (τ q)) (b q)
      (U (b q)) (V (b q)) (W (b q))) z := by
  have c := nablaRicci_cont S h.solution
  simp only [pForm_eval,hamiltonPAt,hamiltonP_apply]
  exact (along_three c hτ hb univ_mem U V W).sub (along_three c hτ hb univ_mem V U W)

omit [BoundarylessManifold I M] in
theorem m_section (h : EternalKappaSolution S J κ)
    (hτ : Continuous τ) (hb : Continuous b) {a : ℝ} (hz : a < τ z) (V W : VF I M) :
    ContinuousAt (fun q => mForm (clock a (τ q)) (S.metric (τ q)) (b q)
      (V (b q)) (W (b q))) z := by
  have c := hamiltonMAt_origin_family_continuous S h.solution a
    (K := Ioi a) (subset_univ _) (fun _ ht => ht)
  apply (along_two c hτ hb (z := z) (Ioi_mem_nhds hz) V W).congr_of_eventuallyEq
  filter_upwards [hτ.continuousAt.eventually (Ioi_mem_nhds hz)] with q hq
  rw [mForm_eval,hamiltonMAt,clock_elapsed hq]

end Harnack.Local
end AncientKRF

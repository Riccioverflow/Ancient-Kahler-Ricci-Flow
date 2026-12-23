import KRFRank.PairTest
import KRFLocal.Test
import KRFLocal.Frame
import KRFPast.Inclusive

/-! # Continuity of the test on the closed time interval -/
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

namespace TwoPlanes
open Harnack.Local
open Harnack Harnack.Jets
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
open Set Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {x : M} {u v : TangentSpace I x}

set_option maxHeartbeats 2000000

set_option backward.isDefEq.respectTransparency false

variable [SigmaCompactSpace M] {F : AncientFlow I M}


variable {P : Type*} [TopologicalSpace P] {z : P} {b : P → M} {τ : P → ℝ}
  {w l : ∀ q, TangentSpace I (b q)}

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M]
    [SigmaCompactSpace M] in
theorem tensor_cont {s : ℕ} {A : ℝ → ∀ y : M, Tensor0SSpace s I y}
    (hA : tensor0SFamilyContinuousOnSet s (Iic 0) A)
    (hτ : Continuous τ) (hb : Continuous b) (ht : ∀ q, τ q ≤ 0) (V : Fin s → VF I M) :
    ContinuousAt (fun q => A (τ q) (b q) (fun i => V i (b q))) z :=
  (hA.eval_continuous (P := P) (τ := τ) (b := b)
    (v := fun i q => V i (b q)) hτ ht hb (fun i =>
      (V i).contMDiff.continuous.comp hb)).continuousAt

omit [BoundarylessManifold I M] in
theorem ip_cont (F : AncientFlow I M) (hτ : Continuous τ) (hb : Continuous b)
    (ht : ∀ q, τ q ≤ 0) (hw : Slot I z b w) (hl : Slot I z b l) :
    ContinuousAt (fun q => (F.S.metric (τ q)).inner (b q) (w q) (l q)) z := by
  apply slot_two hw hl (fun q => ip (F.S.metric (τ q)) (b q))
  intro U V
  have hc := tensor_cont F.onPast.smoothMetric.metricTensor_cont hτ hb ht
    (z := z) ![U,V]
  have he (x : M) : (fun i => ![U,V] i x) = vec2 (I := I) (U x) (V x) := by
    funext i; fin_cases i <;> rfl
  simp only [he,MetricCompatibility.Tensor.metricTensorField_apply] at hc
  exact hc

omit [BoundarylessManifold I M] in
theorem bisec_cont (F : AncientFlow I M) (hk : F.Kahler J)
    (hτ : Continuous τ) (hb : Continuous b) (ht : ∀ q, τ q ≤ 0)
    (hw : Slot I z b w) (hl : Slot I z b l) :
    ContinuousAt (fun q => bisec (paperRm (F.S.metric (τ q)) (b q)) (J (b q)) (w q) (l q)) z := by
  apply slot_four hw (hw.rotate (hk 0 le_rfl)) hl (hl.rotate (hk 0 le_rfl))
    (fun q => kForm (F.S.metric (τ q)) (b q))
  intro U V W X
  have hc := tensor_cont F.onPast.rm04Cont hτ hb ht (z := z) ![U,V,W,X]
  have he (x : M) : (fun i => ![U,V,W,X] i x) = vec4 (I := I) (U x) (V x) (W x) (X x) := by
    funext i; fin_cases i <;> rfl
  simp only [he] at hc
  simp only [kForm_eval,paperRm]
  exact hc.neg

omit [BoundarylessManifold I M] in
theorem onPair_cont (F : AncientFlow I M) (hk : F.Kahler J)
    (hτ : Continuous τ) (hb : Continuous b) (ht : ∀ q, τ q ≤ 0)
    (hw : Slot I z b w) (hl : Slot I z b l) :
    ContinuousAt (fun q => onPair J (b q) (w q) (l q)
      (metricRm04 (F.S.metric (τ q)) (b q))) z := by
  simp only [onPair_rm,KahlerIdentities.difference]
  exact (((bisec_cont F hk hτ hb ht hw hw).add (bisec_cont F hk hτ hb ht hl hl)).sub
    (continuousAt_const.mul (bisec_cont F hk hτ hb ht hw hl))).neg

end TwoPlanes
end AncientKRF
end

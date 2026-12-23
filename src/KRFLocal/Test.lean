import KRFLocal.Components
import KRFLocal.Multilinear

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

variable [SigmaCompactSpace M] {w v : ∀ q, TangentSpace I (b q)}
  {a : ℝ} {ρ : ℝ → M → ℝ}

omit [BoundarylessManifold I M] in
theorem metric (h : EternalKappaSolution S J κ) (hτ : Continuous τ) (hb : Continuous b)
    (hw : Slot I z b w) (hv : Slot I z b v) :
    ContinuousAt (fun q => ip (S.metric (τ q)) (b q) (w q) (v q)) z :=
  slot_two hw hv _ (metric_section h hτ hb z)

theorem test (h : EternalKappaSolution S J κ) (hτ : Continuous τ) (hb : Continuous b)
    (hz : a < τ z) (hw : Slot I z b w) (hv : Slot I z b v) :
    ContinuousAt (fun q => ((system h a).D (τ q) (b q)).test (w q) (v q)) z := by
  have hm := slot_two hw hw (fun q => mForm (clock a (τ q)) (S.metric (τ q)) (b q))
    (m_section h hτ hb hz)
  have hp := slot_three hw hv hw (fun q => pForm (S.metric (τ q)) (b q))
    (p_section h hτ hb z)
  have hk := slot_four hw hv hw hv (fun q => kForm (S.metric (τ q)) (b q))
    (k_section h hτ hb z)
  exact (hm.add (continuousAt_const.mul hp)).add hk

theorem perturbed_at (h : EternalKappaSolution S J κ) (hτ : Continuous τ) (hb : Continuous b)
    (hz : a < τ z) (hw : Slot I z b w) (hv : Slot I z b v)
    (hρ : ContinuousAt (fun p : ℝ × M => ρ p.1 p.2) (τ z,b z)) (ε L : ℝ) :
    ContinuousAt (fun q => (system h a).test ρ ε L a (τ q) (b q) (w q) (v q)) z := by
  have hψ : ContinuousAt (fun q => psi ε L a (τ q)) z :=
    (psi_deriv ε L a _).continuousAt.comp hτ.continuousAt
  have hδ : ContinuousAt (fun q => deltaFactor ε L a (τ q)) z :=
    (deltaFactor_deriv ε L a _ hz).continuousAt.comp hτ.continuousAt
  have hr : ContinuousAt (fun q => ρ (τ q) (b q)) z :=
    ContinuousAt.comp (f := fun q => (τ q,b q)) hρ (hτ.prodMk hb).continuousAt
  have hj := hw.rotate (h.kahler 0)
  have hp := (test h hτ hb hz hw hv).add (test h hτ hb hz hj hv)
  exact hp.add (((hδ.mul hr).add (hψ.mul (metric h hτ hb hv hv))).mul (metric h hτ hb hw hw))

end Harnack.Local
end AncientKRF

import KRFRank.DensityJet

/-! # Joint continuity of the Ricci product up to the terminal time

The restriction to the time domain follows the curvature continuity proof in
DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.CurvatureContinuity. -/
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
open Harnack Harnack.Height Harnack.Jets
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
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 320000

set_option backward.isDefEq.respectTransparency false

variable [SigmaCompactSpace M] {F : AncientFlow I M}

omit [BoundarylessManifold I M] in
theorem productDensity_cont (F : AncientFlow I M) :
    ContinuousOn (fun p : ℝ × M => productDensity F p.1 p.2) (Iic 0 ×ˢ univ) := by
  have hr : ContinuousOn (fun p : ℝ × M => normSq0S (F.S.metric p.1) p.2 2 (F.S.ricci p.1 p.2)) (Iic 0 ×ˢ univ) := by
    have hc := continuous_normSq0S_family (s := 2) (K := Iic 0) F.S.metric (fun s y => F.S.ricci s y)
      F.onPast.smoothMetric.metricTensor_cont F.onPast.ricciCont
    rw [continuousOn_iff_continuous_domRestrict]
    have hm : Continuous (fun p : Iic (0:ℝ) ×ˢ (univ : Set M) =>
        ((⟨p.1.1,p.2.1⟩ : Iic (0:ℝ)),p.1.2)) :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
    apply (hc.comp hm).congr
    intro p
    rfl
  have hs : ContinuousOn (fun p : ℝ × M => F.S.scalar p.1 p.2) (Iic 0 ×ˢ univ) :=
    F.onPast.scalarCont
  have hw := (hs.pow 2).sub ((continuousOn_const (c := (2:ℝ))).mul hr)
  apply hw.congr
  intro p _
  rfl

end TwoPlanes
end AncientKRF
end

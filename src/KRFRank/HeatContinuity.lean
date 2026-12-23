import KRFRank.HeatIntegral

/-! # Continuity of both heat functionals at the initial density -/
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


open DifferentialGeometry.Analysis.Integration.Measure.Parametric

theorem HeatDensity.fisher_nonneg (h : HeatDensity g u) (ht : 0 ≤ t) :
    0 ≤ fisher g (u t) :=
  integral_nonneg (fun x => mul_nonneg (h.pos t ht x).le (gradSq_nonneg g _ x))

theorem HeatDensity.fisher_cont (h : HeatDensity g u) {T : ℝ} (hT : 0 < T) :
    ContinuousOn (fun s => fisher g (u s)) (Icc 0 T) := by
  let : IsFiniteMeasure (μg g) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hl : ContMDiffOn (𝓘(ℝ,ℝ).prod I) Iᵣ ∞
      (fun p : ℝ × M => logDensity u p.1 p.2) (Icc 0 T ×ˢ univ) := by
    intro p hp
    exact (Real.contDiffAt_log.2 (h.pos p.1 hp.1.1 p.2).ne').contMDiffAt.comp_contMDiffWithinAt
      p (h.joint T hT p hp)
  refine integral_contOn_compact (μg g)
    (fun s x => u s x * gradSq g (logDensity u s) x) isCompact_Icc ?_
  refine (h.joint T hT).continuousOn.mul ?_
  intro p hp
  exact (normGradSqFun_contMDiffWithinAt (Icc 0 T) g (logDensity u) hl hp.1 p.2).continuousWithinAt

theorem HeatDensity.relative_cont [Nonempty M] (h : HeatDensity g u) {T : ℝ} (hT : 0 < T) :
    ContinuousOn (fun s => relative g (u s)) (Icc 0 T) := by
  let : IsFiniteMeasure (μg g) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hc := (h.joint T hT).continuousOn
  exact integral_contOn_compact (μg g) (fun s x => u s x * Real.log (u s x * surfaceArea g))
    isCompact_Icc (hc.mul ((hc.mul continuousOn_const).log
      (fun p hp => (mul_pos (h.pos p.1 hp.1.1 p.2) (surfaceArea_pos g)).ne')))


end AncientKRF.EntropyRigidity
end

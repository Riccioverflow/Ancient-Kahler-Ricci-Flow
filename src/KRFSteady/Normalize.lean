import KRFSteady.Soliton
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Identities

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

namespace Harnack.Steady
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
open Set Filter Jets DifferentialGeometry.Analysis.Calculus
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family
open CovariantDerivative Realization
open scoped RealInnerProductSpace
open RankMP
open Minimum Ancient Strong
theorem commute (hk : IsKahler g J) (x : M) (v : TangentSpace I x) :
    ricciSharp g x (J x v) = J x (ricciSharp g x v) := by
  rw [sharp_eq_raised,sharp_eq_raised,hk.ricci_commutes]

theorem rotated (hk : IsKahler g J) (X : VF I M)
    (hx : ∀ x u, metricCov g (fun y => X y) x u = -ricciSharp g x u) :
    KillingField g (hk.rotate X) := by
  intro x u v
  have e (w : TangentSpace I x) :
      leviCivitaConnection g (hk.rotate X) x w = -(J x (ricciSharp g x w)) := by
    refine (hk.parallel X X.contMDiff x w).trans ?_
    rw [show leviCivitaConnection g X x w = _ from hx x w,map_neg]
  rw [e,e,map_neg,neg_apply,map_neg,kahler_skew hk,g.symm x u,← commute hk,
      inner_ricciSharp,inner_ricciSharp,ricciTensor_symm g x u (J x v)]
  ring

variable [SigmaCompactSpace M] [SimplyConnectedSpace M] [T2Space (TangentBundle I M)]
  [NeZero (Module.finrank ℝ E)] {p : M}

theorem hamilton (hp : Positive S) (h : EternalKappaSolution S J κ) (peak : ScalarPeak S p)
    (t : ℝ) (ht : 0 ≤ t) (x : M) :
    S.scalar t x + (S.metric t).inner x (vector S t x) (vector S t x) = 1 := by
  obtain ⟨f,hf,hv⟩ := potential hp h peak t
  obtain ⟨c,hc⟩ := gradientRicciSoliton_hamilton_constant hf
  have q (y) : S.scalar t y + (S.metric t).inner y (vector S t y) (vector S t y) = c := by
    have e := hc y
    rw [hv,zero_mul,sub_zero] at e
    simpa only [metricScalarAt,SolutionFamily.scalar_apply,SolutionFamily.ricciAt] using e
  have fixed := (equality_all h peak hp).fixed t ht
  have e := q p
  rw [fixed.1,fixed.2,map_zero,add_zero] at e
  exact (q x).trans e.symm

end Harnack.Steady
end AncientKRF

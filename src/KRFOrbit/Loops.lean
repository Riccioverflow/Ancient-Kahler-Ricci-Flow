import KRFOrbit.Speed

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

namespace Orbit
open Set Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.LieDerivative
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open Harnack Harnack.Steady Harnack.Minimum
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
  {p : M} {X : SmoothField I M}
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
variable [SigmaCompactSpace M] {h : EternalKappaSolution S J κ}

def angular (d : Harnack.Steady.Reduction S h p) : SmoothField I M :=
  (h.kahler 0).rotate (field d.pos h 0)

theorem angular_norm (d : Harnack.Steady.Reduction S h p) (x : M) :
    S.scalar 0 x + (S.metric 0).inner x (angular d x) (angular d x) = 1 := by
  change S.scalar 0 x + (S.metric 0).inner x (J x (vector S 0 x)) (J x (vector S 0 x)) = _
  rw [(h.kahler 0).orthogonal]
  exact d.normalized _ le_rfl x

theorem angular_cov (d : Harnack.Steady.Reduction S h p) (x : M) (v : TangentSpace I x) :
    leviCivitaConnection (S.metric 0) (angular d) x v = -J x (ricciSharp (S.metric 0) x v) := by
  let V := field d.pos h 0
  refine ((h.kahler 0).parallel V V.contMDiff x v).trans ?_
  rw [show leviCivitaConnection (S.metric 0) V x v = _ from d.spatial 0 x v,map_neg]

structure Loops (d : Harnack.Steady.Reduction S h p) : Prop where
  periodic : ∃ T : ℝ, 0 < T ∧ ∀ K : Set M, IsCompact K →
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ,ℝ) I ∞ γ ∧ IsMIntegralCurve γ (angular d) ∧
      γ 0 ∉ K ∧ γ T = γ 0 ∧
      ∀ t ∈ Icc 0 T, riemannianEDistOf (S.metric 0) (γ 0) (γ t) ≤ ENNReal.ofReal T

theorem loops [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] [ConnectedSpace M]
    (d : Harnack.Steady.Reduction S h p) (peak : ScalarPeak S p) : Loops d := by
  have norm (x : M) : (S.metric 0).inner x (angular d x) (angular d x) ≤ 1 :=
    (le_add_of_nonneg_left (peak.bounds 0 x).1).trans_eq (angular_norm d x)
  have hc := complete (h.complete 0) p norm
  have az : angular d p = 0 := by
    change J p (vector S 0 p) = 0
    rw [(d.fixed 0 le_rfl).2,map_zero]
  obtain ⟨f,hf,_⟩ := d.gradient 0
  obtain ⟨T,ht,z⟩ := periodic hf (h.complete 0) hc (d.killing 0) az (d.pos 0)
    (h.kahler 0) (h.bk 0 p) (angular_cov d p)
  refine ⟨T,ht,fun K hk => ?_⟩
  obtain ⟨x,hx,e⟩ := z K hk
  refine ⟨curveAt (angular d) hc x,(speed hc x).1,curveAt_integralCurve _ hc x,?_,?_,?_⟩
  · rwa [curveAt_zero (angular d) hc x]
  · rw [curveAt_zero (angular d) hc x]
    exact e
  · intro t ht'
    rw [curveAt_zero (angular d) hc x]
    exact distance hc norm x ht'

end Orbit
end AncientKRF

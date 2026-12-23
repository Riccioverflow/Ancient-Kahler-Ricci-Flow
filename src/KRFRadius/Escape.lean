import KRFRadius.Chart
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius
open DifferentialGeometry.Geometry.Comparison.Volume.Bishop
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

namespace AncientKRF
namespace Radius
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M} {κ D s K : ℝ}

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup TensorField.tangentSpaceNormedSpace
attribute [local instance] measurableE borelE
local notation "N" => Module.finrank ℝ E
open DifferentialGeometry.Geometry.Metric.SolutionBasic

variable [CompleteSpace E] [BoundarylessManifold I M]
  [ConnectedSpace M] [T2Space (TangentBundle I M)]
  {S : SolutionFamily (I := I) (M := M)} {p : M} {h : EternalKappaSolution S J κ}

set_option maxHeartbeats 800000 in
theorem escape (d : Harnack.Steady.Reduction S h p) (peak : ScalarPeak S p)
    (q : Orbit.Loops d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r →
      ∃ x, ENNReal.ofReal r < riemannianEDistOf (S.metric 0) p x ∧ ε < S.scalar 0 x := by
  obtain ⟨D,hd,δ,hδ,hc⟩ := Radial.chart_failure d peak q
  obtain ⟨s,hs,hr⟩ := scale E hd (h.nc 0).1
  have hs' := hd.trans hs
  obtain ⟨K,hk,hpi,he⟩ := curvature_scale N (show 0 < 8*s by positivity)
  let ε := min δ (min (1/s^2) (K/(2*(N:ℝ)^2+1)))
  refine ⟨ε,by unfold ε; positivity,fun r hR => ?_⟩
  obtain ⟨x,hx,hz⟩ := hc _ ((h.complete 0).closedEBall_isCompact p (r+8*s))
  by_contra! hn
  have low : ∀ y ∈ riemannianBallOf (S.metric 0) x (8*s), S.scalar 0 y ≤ ε := by
    intro y hy
    apply hn
    by_contra! hu
    apply hx
    change riemannianEDistOf (S.metric 0) p x ≤ ENNReal.ofReal (r+8*s)
    rw [ENNReal.ofReal_add hR.le (by positivity)]
    refine (riemannianEDistOf_triangle _ _ y _).trans (add_le_add hu ?_)
    rw [riemannianEDistOf_comm]
    exact le_of_lt hy
  obtain ⟨F,a,b⟩ := chart (h.complete 0) (h.kahler 0) (h.bk 0) (h.nc 0) x hd hs hr hk hpi he
    (fun y hy => by
      have e : S.scalar 0 y = metricScalarAt (S.metric 0) y := by
        simp [metricScalarAt,SolutionFamily.scalar_apply,SolutionFamily.ricciAt]
      rw [← e]
      exact (low y hy).trans (min_le_right _ _))
  obtain ⟨y,hy,hy'⟩ := hz F a b
  exact hy'.not_ge ((low y (lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal (by linarith)))).trans
    (min_le_left _ _))

end Radius
end AncientKRF

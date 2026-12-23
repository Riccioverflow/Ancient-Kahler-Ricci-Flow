import KRFRank.ClosestDimension
import DifferentialGeometry.Geometry.Geodesic.Ray

/-! # A geodesic realizing the distance between compact sets -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Topology Manifold ContDiff NNReal ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Exponential.Intrinsic
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Frankel
open Sphere.Ray
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {g : SmoothRiemannianMetric I M}
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative


variable {c : ℝ → M} {L : ℝ} {V : ∀ t, TangentSpace I (c t)} {J : TangentJ I M}
  {hn : IsMetricNorm (I := I) (M := M) g} {A B : Set M}
local notation "vel" => fun t : ℝ => mfderiv Iᵣ I c t (1:ℝ)


variable [T2Space (TangentBundle I M)] [ConnectedSpace M]

omit [CompleteSpace M] [IsContinuousRiemannianBundle E fun x : M => TangentSpace I x] in
theorem closest (hn : IsMetricNorm (I := I) (M := M) g) (hc : RiemannianMetricComplete g)
    (ha : IsCompact A) (hb : IsCompact B) (h₁ : A.Nonempty) (h₂ : B.Nonempty)
    (hd : Disjoint A B) : ∃ (c : ℝ → M) (L : ℝ), Closest g A B c L := by
  obtain ⟨⟨p,q⟩,⟨hp,hq⟩,hm⟩ := (ha.prod hb).exists_isMinOn (h₁.prod h₂)
    (show Continuous (fun z : M × M => dist z.1 z.2) from continuous_fst.dist continuous_snd).continuousOn
  have hne : p ≠ q := fun he => Set.disjoint_left.mp hd hp (he.symm ▸ hq)
  obtain ⟨c,h₀,hL,hs,hg,hu,_⟩ := exists_unitSpeed_minimizing_geodesic_of_complete g hc p q hne
  rw [riemannianEDistOf_eq_riemannianEDist g hn,← IsRiemannianManifold.out,
    edist_dist,ENNReal.toReal_ofReal dist_nonneg] at hL
  refine ⟨c,dist p q,by rwa [h₀],by rwa [hL],dist_pos.mpr hne,hs,fun t => (hg t).hasGeodesicEquationAt g,hu,?_⟩
  exact fun x hx y hy => hm (show (x,y) ∈ A ×ˢ B from ⟨hx,hy⟩)

end AncientKRF.Frankel
end

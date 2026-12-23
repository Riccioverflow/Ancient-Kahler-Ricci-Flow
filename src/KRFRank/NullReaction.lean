import KRFRank.NullHessian
import KRFRank.PairDrift
import KRFRank.PairTime

/-! # The curvature reaction at any null bisectional pair is nonpositive -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]


open DifferentialGeometry.Geometry.Geodesic.Equation


open DifferentialGeometry.RicciFlow
variable {F : AncientFlow I M} {t : ℝ}

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem null_drift (hk : IsKahler g J) (hb : NonnegBK (paperRm g x) (J x))
    (hm : bisec (paperRm g x) (J x) u v = 0) :
    ricciDrift g x (vec4 u (J x u) v (J x v)) = 0 := by
  apply IsLocalMax.hasDerivAt_eq_zero _ (line_drift hk x u v)
  have hz (a : TangentSpace I x) : ricPath g x a 0 = a := by simp [ricPath]
  filter_upwards with r
  have he := hm.le.trans (hb (ricPath g x u r) (ricPath g x v r))
  simpa only [hz,bisec,paperRm,metricRm04StandardAt_apply,metricRm04_apply,
    neg_le_neg_iff] using he

theorem null_reaction (hk : F.Kahler J) (hb : F.HasBK J) (ht : t < 0)
    (hm : bisec (paperRm (F.S.metric t) x) (J x) u v = 0) :
    let g := F.S.metric t
    curvatureQuadraticCombination g (metricRm04 g) x (vec4 u (J x u) v (J x v)) ≤ 0 := by
  have hb' (s) (hs : s ≤ 0) (y) := (complexBK_iff ((hk s hs).identities y)).mp (hb s hs y)
  let g := F.S.metric t
  let w := vec4 (I := I) u (J x u) v (J x v)
  have he : HasDerivAt (fun s => metricRm04 (F.S.metric s) x w)
      (roughLap0SField g (metricRm04 g) x w -
        2 * curvatureQuadraticCombination g (metricRm04 g) x w - ricciDrift g x w) t :=
    riemann_hasDerivAt_of_solution F.S F.onPast ⟨t,ht⟩ x w
  have hs : IsLocalMax (fun s => metricRm04 (F.S.metric s) x w) t := by
    filter_upwards [Iic_mem_nhds ht] with s hs
    have ha := hm.le.trans (hb' s hs x u v)
    simpa only [w,bisec,paperRm,metricRm04StandardAt_apply,metricRm04_apply,
      neg_le_neg_iff] using ha
  have ht' := hs.hasDerivAt_eq_zero he
  have hl := null_lap (hk t ht.le) (F.complete t ht.le) hm (hb' t ht.le)
  have hd := null_drift (hk t ht.le) (hb' t ht.le x) hm
  dsimp only [g,w] at ht' ⊢
  linarith only [ht',hl,hd]

end AncientKRF.TwoPlanes
end

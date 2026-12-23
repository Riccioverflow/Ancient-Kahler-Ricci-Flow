import KRFRank.EinsteinMaximum

/-! # The horizontal Laplacian at an arbitrary line of a positive Einstein metric -/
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
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

omit [CompleteSpace E] [I.Boundaryless] in
theorem Einstein.ricci_sharp (he : Einstein g l) (u : TangentSpace I x) :
    ricciSharp g x u = l • u := by
  by_contra hn
  let w := ricciSharp g x u - l • u
  have hp : 0 < g.inner x w w := g.pos _ _ (sub_ne_zero.mpr hn)
  have ht : g.inner x w w = 0 := by
    change g.inner x (ricciSharp g x u - l • u) w = 0
    simp only [w,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,inner_ricciSharp,he x]
    ring
  exact hp.ne' ht

theorem Einstein.drift_line (he : Einstein g l) (hk : IsKahler g J) (u : TangentSpace I x) :
    ricciDrift g x (vec4 u (J x u) u (J x u)) =
      -4*l*bisec (paperRm g x) (J x) u u := by
  let c := bisec (paperRm g x) (J x) u u
  have hd : HasDerivAt (fun t : ℝ => -((1+t*l)^4*c)) (-4*l*c) 0 := by
    have h := (((((hasDerivAt_id' (0:ℝ)).mul_const l).const_add 1).pow 4).mul_const c).neg
    refine h.congr_deriv ?_
    ring
  refine (line_drift hk x u u).unique (hd.congr_of_eventuallyEq ?_)
  filter_upwards with t
  have h₀ : ricPath g x u t = (1+t*l) • u := by
    rw [ricPath,he.ricci_sharp,add_smul,one_smul,mul_smul]
  dsimp only [c]
  rw [h₀,← (hk.identities x).hol_scale (paperRm_smul g x)]
  simp only [bisec,paperRm,metricRm04StandardAt_apply,neg_neg,metricRm04_apply]

theorem Einstein.line_laplacian (he : Einstein g l) (hl : 0 < l)
    (hk : IsKahler g J) (u : TangentSpace I x) :
    roughLap0SField g (metricRm04 g) x (vec4 u (J x u) u (J x u)) =
      2 * (curvatureQuadraticCombination g (metricRm04 g) x (vec4 u (J x u) u (J x u))
      - l * bisec (paperRm g x) (J x) u u) := by
  have hs := he.static hl x (vec4 u (J x u) u (J x u))
  rw [he.drift_line hk] at hs
  have hr : metricRm04 g x (vec4 u (J x u) u (J x u)) =
      -bisec (paperRm g x) (J x) u u := by
    simp only [bisec,paperRm,metricRm04StandardAt_apply,neg_neg,metricRm04_apply]
  rw [hr] at hs
  linarith only [hs]


end AncientKRF.TwoPlanes
end

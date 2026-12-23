import KRFFactor.OrthogonalBlock

/-! # The mixed connection coefficients of an orthogonal Kähler product vanish -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.VectorField DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality
namespace AncientKRF.Factor
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E F H K M X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [CompleteSpace F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X] [T2Space X]
  {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric J X}
  {A : TangentJ I M} {B : TangentJ J X}
  {U : TangentJ (I.prod J) (M × X)}

  {Q : SmoothRiemannianMetric (I.prod J) (M × X)}

open DifferentialGeometry.Geometry.Connection.ConnectionDifference
open DifferentialGeometry.Geometry.Operator


theorem OrthogonalBlocks.preserve (hz : OrthogonalBlocks Q)
    (hq : IsKahler Q U) (hk : IsKahler (g.prod h) U)
    (hu : ∀ p v, U p v = (A p.1 v.1,B p.2 v.2))
    (p : M × X) (v : TangentSpace I p.1) (w : TangentSpace J p.2)
    (r : TangentSpace (I.prod J) p) :
    Q.inner p (connectionDifference Q (g.prod h) p (v,0) r) (0,w) = 0 ∧
    Q.inner p (v,0) (connectionDifference Q (g.prod h) p (0,w) r) = 0 := by
  have d := hz.derivative g h p v w r
  have dr := hz.derivative g h p (A p.1 v) w (U p r)
  have he : (A p.1 v,(0 : TangentSpace J p.2)) = U p (v,0) := by
    rw [hu]
    change _ = (A p.1 v,B p.2 0)
    rw [map_zero]
  rw [he,difference_rotate hq hk,difference_rotate_right hq hk,hq.square,
    map_neg,neg_apply,difference_rotate_right hq hk,hq.orthogonal] at dr
  constructor <;> linarith only [d,dr]

theorem OrthogonalBlocks.mixed (hz : OrthogonalBlocks Q)
    (hq : IsKahler Q U) (hk : IsKahler (g.prod h) U)
    (hu : ∀ p v, U p v = (A p.1 v.1,B p.2 v.2))
    (p : M × X) (v : TangentSpace I p.1) (w : TangentSpace J p.2) :
    connectionDifference Q (g.prod h) p (v,0) (0,w) = 0 := by
  let z := connectionDifference Q (g.prod h) p (v,0) (0,w)
  have h₁ : Q.inner p z (z.1,0) = 0 := by
    have ht := (hz.preserve hq hk hu p z.1 w (v,0)).2
    rw [difference_comm] at ht
    rw [Q.symm]
    exact ht
  have h₂ : Q.inner p z (0,z.2) = 0 := (hz.preserve hq hk hu p v _ (0,w)).1
  have he : ((z.1,0) : TangentSpace (I.prod J) p) + (0,z.2) = z :=
    Prod.ext (add_zero _) (zero_add _)
  by_contra hn
  apply (Q.pos p z hn).ne'
  exact (congrArg (Q.inner p z) he).symm.trans (by rw [map_add,h₁,h₂,add_zero])

end AncientKRF.Factor
end

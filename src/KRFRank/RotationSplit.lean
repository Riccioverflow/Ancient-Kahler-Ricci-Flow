import KRFRank.ProductRotation

/-! # A parallel rotation respecting the first projector splits on the two factors -/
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



omit [CompleteSpace E] [CompleteSpace F]

omit [T2Space M] [I.Boundaryless] [FiniteDimensional ℝ E] in
theorem inner_separate (g : SmoothRiemannianMetric I M) (x : M)
    {u v : TangentSpace I x} (he : ∀ w, g.inner x u w = g.inner x v w) : u = v := by
  by_contra hn
  have hp := g.pos x (u-v) (sub_ne_zero.mpr hn)
  rw [map_sub (g.inner x) u v,sub_apply,he,sub_self] at hp
  exact lt_irrefl _ hp

theorem split_rotation [PreconnectedSpace M] [PreconnectedSpace X]
    (k : IsKahler (g.prod h) U)
    (hc : ∀ z (v : TangentSpace (I.prod J) z), U z (v.1,0) = ((U z v).1,0))
    (p : M) (q : X) :
    ∃ (A : TangentJ I M) (B : TangentJ J X), ∀ z v, U z v = (A z.1 v.1,B z.2 v.2) := by
  let A : TangentJ I M := fun x => (LinearMap.fst ℝ _ _).comp
    ((U (x,q)).comp (LinearMap.inl ℝ (TangentSpace I x) (TangentSpace J q)))
  let B : TangentJ J X := fun y => (LinearMap.snd ℝ _ _).comp
    ((U (p,y)).comp (LinearMap.inr ℝ (TangentSpace I p) (TangentSpace J y)))
  have hr (z) (v : TangentSpace (I.prod J) z) :
      U z (0,v.2) = (0,(U z v).2) := by
    let t : TangentSpace (I.prod J) z := (v.1,0)
    have hv : ((0,v.2) : TangentSpace (I.prod J) z) = v - t :=
      Prod.ext (sub_self _).symm (sub_zero _).symm
    rw [hv,map_sub,show U z t = ((U z v).1,0) from hc z v]
    exact Prod.ext (sub_self _) (sub_zero _)
  refine ⟨A,B,?_⟩
  rintro ⟨x,y⟩ v
  apply Prod.ext
  · suffices he : ∀ w, g.inner x (U (x,y) v).1 w = g.inner x (A x v.1) w by
      exact inner_separate g x he
    intro w
    have hh := rotate_left k x y q v.1 w
    rw [hc (x,y) v,SmoothRiemannianMetric.prod_inner,SmoothRiemannianMetric.prod_inner] at hh
    simpa only [map_zero,zero_apply,add_zero] using! hh
  suffices he : ∀ w, h.inner y (U (x,y) v).2 w = h.inner y (B y v.2) w by
    exact inner_separate h y he
  intro w
  have hh := rotate_right k y x p v.2 w
  rw [hr (x,y) v,SmoothRiemannianMetric.prod_inner,SmoothRiemannianMetric.prod_inner] at hh
  simpa only [map_zero,zero_apply,zero_add] using! hh

end AncientKRF.Factor
end

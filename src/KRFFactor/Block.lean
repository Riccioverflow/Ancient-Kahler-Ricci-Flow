import KRFFactor.Restrict

/-! # Bisectional curvature on the slices of a holomorphic product -/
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

/-- Two-factor holomorphicity, formulated entirely with tangent maps. -/
def Preserves {D L Z : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace L] {R : ModelWithCorners ℝ D L} [TopologicalSpace Z] [ChartedSpace L Z]
    (e : (M × X) ≃ₘ⟮I.prod J,R⟯ Z)
    (W : TangentJ R Z) (A : TangentJ I M) (B : TangentJ J X) : Prop :=
  ∀ x (v : TangentSpace (I.prod J) x), mfderiv (I.prod J) R e x (A x.1 v.1,B x.2 v.2) =
    W (e x) (mfderiv (I.prod J) R e x v)

theorem bk_slices (k : IsKahler (g.prod h) U)
    (hu : ∀ x v, U x v = (A x.1 v.1,B x.2 v.2))
    (x : M) (y : X) (hb : BKAt (g.prod h) U (x,y)) :
    BKAt g A x ∧ BKAt h B y := by
  have b := (complexBK_iff (k.identities _)).mp hb
  constructor
  · apply (complexBK_iff ((kahler_left k hu y).identities x)).mpr
    intro v w
    have he := b (v,0) (w,0)
    unfold bisec paperRm at he ⊢
    rw [hu,hu,eq_inner_riem,riemannOp_productMetric,SmoothRiemannianMetric.prod_inner] at he
    rw [eq_inner_riem]
    simpa only [map_zero,zero_apply,add_zero] using he
  · apply (complexBK_iff ((kahler_right k hu x).identities y)).mpr
    intro v w
    have he := b (0,v) (0,w)
    unfold bisec paperRm at he ⊢
    rw [hu,hu,eq_inner_riem,riemannOp_productMetric,SmoothRiemannianMetric.prod_inner] at he
    rw [eq_inner_riem]
    simpa only [map_zero,zero_apply,zero_add] using he

variable {D L Z : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [CompleteSpace D] [TopologicalSpace L]
  {R : ModelWithCorners ℝ D L} [R.Boundaryless] [TopologicalSpace Z] [ChartedSpace L Z]
  [IsManifold R ∞ Z] [T2Space Z] {W : TangentJ R Z} {f : SmoothRiemannianMetric R Z}

theorem geometry_slices (e : (M × X) ≃ₘ⟮I.prod J,R⟯ Z)
    (hj : Preserves e W A B) (he : pullbackMetricCross f e = g.prod h)
    (hk : IsKahler f W) (hb : ∀ z, BKAt f W z) (x : M) (y : X) :
    IsKahler g A ∧ IsKahler h B ∧ BKAt g A x ∧ BKAt h B y := by
  have k := Descent.kahler_cross e hk
  have b := Descent.bk_cross e hk (x,y) (hb _)
  rw [he] at k b
  have hu : ∀ z v, Descent.cross e W z v = (A z.1 v.1,B z.2 v.2) := by
    intro z v
    apply (e.mfderivToContinuousLinearEquiv (by simp) z).injective
    exact (Descent.cross_apply e W z v).trans (hj z v).symm
  exact ⟨kahler_left k hu y,kahler_right k hu x,bk_slices k hu x y b⟩

end AncientKRF.Factor
end

import KRFFactor.AlongSlice
import DifferentialGeometry.Geometry.Metric.Pullback.Local.Defs

/-! # Reconstruction from the induced metrics of two transverse slices -/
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

def sliceLeft (Q : SmoothRiemannianMetric (I.prod J) (M × X)) (q : X) :
    SmoothRiemannianMetric I M :=
  Q.pullbackOfImmersion (fun x => (x,q)) (contMDiff_id.prodMk contMDiff_const) (by
    intro x v w h
    rw [mfderiv_prod_left] at h
    exact congrArg Prod.fst h)

def sliceRight (Q : SmoothRiemannianMetric (I.prod J) (M × X)) (p : M) :
    SmoothRiemannianMetric J X :=
  Q.pullbackOfImmersion (fun y => (p,y)) (contMDiff_const.prodMk contMDiff_id) (by
    intro y v w h
    rw [mfderiv_prod_right] at h
    exact congrArg Prod.snd h)

omit [CompleteSpace E] [I.Boundaryless] [CompleteSpace F] [J.Boundaryless]
  [FiniteDimensional ℝ F] [T2Space X] in
theorem sliceLeft_inner (q : X) (x : M) (v w : TangentSpace I x) :
    (sliceLeft Q q).inner x v w = Q.inner (x,q) (v,0) (w,0) := by
  unfold sliceLeft
  rw [SmoothRiemannianMetric.pullbackOfImmersion_inner,mfderiv_prod_left]
  rfl

omit [CompleteSpace E] [I.Boundaryless] [CompleteSpace F] [J.Boundaryless]
  [FiniteDimensional ℝ E] [T2Space M] in
theorem sliceRight_inner (p : M) (y : X) (v w : TangentSpace J y) :
    (sliceRight Q p).inner y v w = Q.inner (p,y) (0,v) (0,w) := by
  unfold sliceRight
  rw [SmoothRiemannianMetric.pullbackOfImmersion_inner,mfderiv_prod_right]
  rfl

omit [CompleteSpace E] [I.Boundaryless] [CompleteSpace F] [J.Boundaryless] in
theorem slices_prod (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J X)
    (p : M) (q : X) : sliceLeft (g.prod h) q = g ∧ sliceRight (g.prod h) p = h := by
  constructor
  · apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [sliceLeft_inner,SmoothRiemannianMetric.prod_inner]
    change g.inner x v w + h.inner q 0 0 = _
    rw [map_zero,add_zero]
  · apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [sliceRight_inner,SmoothRiemannianMetric.prod_inner]
    change g.inner p 0 0 + h.inner y v w = _
    rw [map_zero,zero_add]

theorem OrthogonalBlocks.product [PreconnectedSpace M] [PreconnectedSpace X]
    (hz : OrthogonalBlocks Q)
    (hq : IsKahler Q U) (hk : IsKahler (g.prod h) U)
    (hu : ∀ p v, U p v = (A p.1 v.1,B p.2 v.2)) (p : M) (q : X) :
    Q = (sliceLeft Q q).prod (sliceRight Q p) := by
  apply SmoothRiemannianMetric.ext_inner
  rintro ⟨x,y⟩ v w
  rw [SmoothRiemannianMetric.prod_inner,sliceLeft_inner,sliceRight_inner]
  have hv (z : TangentSpace (I.prod J) (x,y)) :
      z = ((z.1,0) : TangentSpace (I.prod J) (x,y)) + (0,z.2) :=
    Prod.ext (add_zero _).symm (zero_add _).symm
  have hz' : Q.inner (x,y) (0,v.2) (w.1,0) = 0 :=
    (Q.symm _ _ _).trans (hz _ _ _)
  conv_lhs => rw [hv v,hv w]; simp only [map_add,add_apply]
  rw [hz,hz',add_zero,zero_add,hz.const_left hq hk hu x y q,hz.const_right hq hk hu y x p]

end AncientKRF.Factor
end

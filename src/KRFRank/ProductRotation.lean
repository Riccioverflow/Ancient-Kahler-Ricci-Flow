import KRFFactor.AlongSlice
import KRFFields.Holomorphic

/-! # A parallel complex structure has constant diagonal blocks along transverse slices -/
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

omit [I.Boundaryless] in
theorem rotate_left (k : IsKahler (g.prod h) U) [PreconnectedSpace X]
    (x : M) (y q : X) (v w : TangentSpace I x) :
    (g.prod h).inner (x,y) (U (x,y) (v,0)) (w,0) =
      (g.prod h).inner (x,q) (U (x,q) (v,0)) (w,0) := by
  obtain ⟨V,rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x v
  obtain ⟨W,rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x w
  have hp (Z : SmoothField I M) (z : X) (r : TangentSpace J z) :
      leviCivitaConnection (g.prod h) (productVectorField Z (0 : SmoothField J X)) (x,z) (0,r) = 0 := by
    rw [leviCivita_productVectorField_apply]
    apply Prod.ext
    · exact map_zero _
    · change leviCivitaConnection h 0 z r = 0
      rw [CovariantDerivative.zero]; rfl
  refine along_slice (J := J) (f := fun z => (x,z)) (g.prod h)
    (k.rotate (productVectorField V 0)) (productVectorField W 0)
    (mdifferentiable_const.prodMk mdifferentiable_id) ?_ ?_ y q
  · intro z r
    rw [mfderiv_prod_right]
    exact (k.parallel _ (productVectorField V (0 : SmoothField J X)).contMDiff (x,z) (0,r)).trans
      (by rw [hp,map_zero])
  intro z r
  rw [mfderiv_prod_right]
  exact hp W z r

omit [J.Boundaryless] in
theorem rotate_right (k : IsKahler (g.prod h) U) [PreconnectedSpace M]
    (y : X) (x p : M) (v w : TangentSpace J y) :
    (g.prod h).inner (x,y) (U (x,y) (0,v)) (0,w) =
      (g.prod h).inner (p,y) (U (p,y) (0,v)) (0,w) := by
  obtain ⟨V,rfl⟩ := ContMDiffSection.exists_eq_at (I := J) (F := F)
    (V := (TangentSpace J : X → Type _)) (n := (⊤ : ℕ∞)) y v
  obtain ⟨W,rfl⟩ := ContMDiffSection.exists_eq_at (I := J) (F := F)
    (V := (TangentSpace J : X → Type _)) (n := (⊤ : ℕ∞)) y w
  have hp (Z : SmoothField J X) (z : M) (r : TangentSpace I z) :
      leviCivitaConnection (g.prod h) (productVectorField (0 : SmoothField I M) Z) (z,y) (r,0) = 0 := by
    rw [leviCivita_productVectorField_apply]
    apply Prod.ext
    · change leviCivitaConnection g 0 z r = 0
      rw [CovariantDerivative.zero]; rfl
    · exact map_zero _
  refine along_slice (J := I) (f := fun z => (z,y)) (g.prod h)
    (k.rotate (productVectorField 0 V)) (productVectorField 0 W)
    (mdifferentiable_id.prodMk mdifferentiable_const) ?_ ?_ x p
  · intro z r
    rw [mfderiv_prod_left]
    exact (k.parallel _ (productVectorField (0 : SmoothField I M) V).contMDiff (z,y) (r,0)).trans
      (by rw [hp,map_zero])
  intro z r
  rw [mfderiv_prod_left]
  exact hp W z r

end AncientKRF.Factor
end

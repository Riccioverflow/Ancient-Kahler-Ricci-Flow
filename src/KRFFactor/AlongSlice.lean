import KRFFactor.MixedConnection
import KRFDescent.Connection
import DifferentialGeometry.Geometry.Coordinates.Calculus.FixedBaseDerivative

/-! # A parallel pairing along a connected slice is constant -/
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


omit [CompleteSpace E] [I.Boundaryless] [CompleteSpace F] [T2Space M] [T2Space X] [FiniteDimensional ℝ F] in
theorem along_slice [PreconnectedSpace X] (g : SmoothRiemannianMetric I M)
    (V W : SmoothField I M) {f : X → M} (hf : MDifferentiable J I f)
    (hV : ∀ x v, leviCivitaConnection g V (f x) (mfderiv J I f x v) = 0)
    (hW : ∀ x v, leviCivitaConnection g W (f x) (mfderiv J I f x v) = 0)
    (x y : X) :
    g.inner (f x) (V (f x)) (W (f x)) = g.inner (f y) (V (f y)) (W (f y)) := by
  have hd := (Metric.contMDiff_metric_inner g V W).mdifferentiable (by simp)
  apply IsLocallyConstant.apply_eq_of_preconnectedSpace
    (f := (fun p => g.inner p (V p) (W p)) ∘ f) _ x y
  apply isLocallyConstant_of_mfderiv_eq_zero (hd.comp hf)
  intro z
  apply ContinuousLinearMap.ext
  intro v
  rw [mfderiv_comp_apply z (hd _) (hf _),Descent.metric_deriv g V W,hV,hW]
  simp only [map_zero,zero_apply,zero_add]

theorem OrthogonalBlocks.parallel_left (hz : OrthogonalBlocks Q)
    (hq : IsKahler Q U) (hk : IsKahler (g.prod h) U)
    (hu : ∀ p v, U p v = (A p.1 v.1,B p.2 v.2))
    (V : SmoothField I M) (x : M) (y : X) (w : TangentSpace J y) :
    leviCivitaConnection Q (productVectorField V (0 : SmoothField J X)) (x,y) (0,w) = 0 := by
  let L := productVectorField V (0 : SmoothField J X)
  have he : connectionDifference Q (g.prod h) (x,y) (L (x,y)) (0,w) = 0 :=
    hz.mixed hq hk hu (x,y) (V x) w
  rw [connectionDifference_apply Q _ L.mdifferentiableAt, sub_eq_zero] at he
  refine he.trans ?_
  unfold L
  rw [leviCivita_productVectorField_apply]
  apply Prod.ext
  · exact map_zero _
  · change leviCivitaConnection h 0 y w = 0
    rw [CovariantDerivative.zero]
    rfl

theorem OrthogonalBlocks.parallel_right (hz : OrthogonalBlocks Q)
    (hq : IsKahler Q U) (hk : IsKahler (g.prod h) U)
    (hu : ∀ p v, U p v = (A p.1 v.1,B p.2 v.2))
    (W : SmoothField J X) (y : X) (x : M) (v : TangentSpace I x) :
    leviCivitaConnection Q (productVectorField (0 : SmoothField I M) W) (x,y) (v,0) = 0 := by
  let R := productVectorField (0 : SmoothField I M) W
  have he : connectionDifference Q (g.prod h) (x,y) (R (x,y)) (v,0) = 0 := by
    rw [difference_comm]
    exact hz.mixed hq hk hu (x,y) v (W y)
  rw [connectionDifference_apply Q _ R.mdifferentiableAt, sub_eq_zero] at he
  refine he.trans ?_
  unfold R
  rw [leviCivita_productVectorField_apply]
  apply Prod.ext
  · change leviCivitaConnection g 0 x v = 0
    rw [CovariantDerivative.zero]
    rfl
  · exact map_zero _

theorem OrthogonalBlocks.const_left [PreconnectedSpace X] (hz : OrthogonalBlocks Q)
    (hq : IsKahler Q U) (hk : IsKahler (g.prod h) U)
    (hu : ∀ p v, U p v = (A p.1 v.1,B p.2 v.2))
    (x : M) (y q : X) (v w : TangentSpace I x) :
    Q.inner (x,y) (v,0) (w,0) = Q.inner (x,q) (v,0) (w,0) := by
  obtain ⟨V,rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x v
  obtain ⟨W,rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x w
  refine along_slice (J := J) (f := fun z => (x,z)) Q (productVectorField V 0)
    (productVectorField W 0) (mdifferentiable_const.prodMk mdifferentiable_id) ?_ ?_ y q
  · intro z r
    rw [mfderiv_prod_right]
    exact hz.parallel_left hq hk hu V x z r
  · intro z r
    rw [mfderiv_prod_right]
    exact hz.parallel_left hq hk hu W x z r

theorem OrthogonalBlocks.const_right [PreconnectedSpace M] (hz : OrthogonalBlocks Q)
    (hq : IsKahler Q U) (hk : IsKahler (g.prod h) U)
    (hu : ∀ p v, U p v = (A p.1 v.1,B p.2 v.2))
    (y : X) (x p : M) (v w : TangentSpace J y) :
    Q.inner (x,y) (0,v) (0,w) = Q.inner (p,y) (0,v) (0,w) := by
  obtain ⟨V,rfl⟩ := ContMDiffSection.exists_eq_at (I := J) (F := F)
    (V := (TangentSpace J : X → Type _)) (n := (⊤ : ℕ∞)) y v
  obtain ⟨W,rfl⟩ := ContMDiffSection.exists_eq_at (I := J) (F := F)
    (V := (TangentSpace J : X → Type _)) (n := (⊤ : ℕ∞)) y w
  refine along_slice (J := I) (f := fun z => (z,y)) Q (productVectorField 0 V)
    (productVectorField 0 W) (mdifferentiable_id.prodMk mdifferentiable_const) ?_ ?_ x p
  · intro z r
    rw [mfderiv_prod_left]
    exact hz.parallel_right hq hk hu V y z r
  · intro z r
    rw [mfderiv_prod_left]
    exact hz.parallel_right hq hk hu W y z r

end AncientKRF.Factor
end

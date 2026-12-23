import KRFFactor.Block
import KRFFactor.KahlerDifference

/-! # Differentiating orthogonality relative to a reference product connection -/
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


def OrthogonalBlocks (Q : SmoothRiemannianMetric (I.prod J) (M × X)) : Prop :=
  ∀ (p : M × X) (v : TangentSpace I p.1) (w : TangentSpace J p.2),
    Q.inner p (v,0) (0,w) = 0

omit [CompleteSpace E] [I.Boundaryless] [CompleteSpace F] [J.Boundaryless] in
theorem OrthogonalBlocks.derivative (hz : OrthogonalBlocks Q)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J X)
    (p : M × X) (v : TangentSpace I p.1) (w : TangentSpace J p.2)
    (r : TangentSpace (I.prod J) p) :
    Q.inner p (connectionDifference Q (g.prod h) p (v,0) r) (0,w) +
    Q.inner p (v,0) (connectionDifference Q (g.prod h) p (0,w) r) = 0 := by
  obtain ⟨V,rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) p.1 v
  obtain ⟨W,rfl⟩ := ContMDiffSection.exists_eq_at (I := J) (F := F)
    (V := (TangentSpace J : X → Type _)) (n := (⊤ : ℕ∞)) p.2 w
  let L := productVectorField V (0 : SmoothField J X)
  let R := productVectorField (0 : SmoothField I M) W
  have hL := L.mdifferentiableAt (x := p)
  have hR := R.mdifferentiableAt (x := p)
  have hm := (leviCivitaConnection_isMetricCompatible Q).apply hL hR r
  change mvfderiv (I := I.prod J) (fun z => Q.inner z (L z) (R z)) p r = _ at hm
  rw [show (fun z => Q.inner z (L z) (R z)) = fun _ => (0:ℝ) from
    funext fun z => hz z (V z.1) (W z.2),mvfderiv_const,zero_apply] at hm
  change Q.inner p (connectionDifference Q (g.prod h) p (L p) r) (R p) +
    Q.inner p (L p) (connectionDifference Q (g.prod h) p (R p) r) = 0
  rw [connectionDifference_apply _ _ hL,connectionDifference_apply _ _ hR,
    map_sub,sub_apply,map_sub]
  have z₁ : Q.inner p ((leviCivitaConnection (g.prod h)).toFun L p r) (R p) = 0 := by
    unfold L
    rw [leviCivita_productVectorField_apply]
    have e := (leviCivitaConnection h).zero
    change leviCivitaConnection h (0 : ∀ y, TangentSpace J y) = 0 at e
    change Q.inner p (_,leviCivitaConnection h (0 : ∀ y, TangentSpace J y) p.2 r.2) _ = _
    rw [e]
    exact hz p _ _
  have z₂ : Q.inner p (L p) ((leviCivitaConnection (g.prod h)).toFun R p r) = 0 := by
    unfold R
    rw [leviCivita_productVectorField_apply]
    have e := (leviCivitaConnection g).zero
    change leviCivitaConnection g (0 : ∀ y, TangentSpace I y) = 0 at e
    change Q.inner p _ (leviCivitaConnection g (0 : ∀ y, TangentSpace I y) p.1 r.1,_) = _
    rw [e]
    exact hz p _ _
  rw [z₁,z₂,sub_zero,sub_zero]
  exact hm.symm

end AncientKRF.Factor
end

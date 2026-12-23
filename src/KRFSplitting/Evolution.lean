import KRFSplitting.Reaction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.PositiveRicci

/-! # Identification with the geometric Ricci evolution equation

In fixed vector arguments the Ricci-square terms have a minus sign.
The Uhlenbeck gauge adds precisely their opposite.
-/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 900000

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.TimeInterval
variable {S : SolutionFamily (I := I) (M := M)}

omit [I.Boundaryless] in
theorem ricciEnd_eq_raised (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    ricciEndAt g (metricRicciAt g x) v = ricEndoRaisedFib g x v := by
  apply inner_ext_at g x
  intro w
  rw [ricciEnd_inner, metricRicciAt_apply_eq_ricciTensor, inner_ricEndoRaisedFib]

omit [I.Boundaryless] in
theorem ricciQuadAt_eq (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x) :
    ricciQuadAt g (metricRicciAt g x) (vec2 v w) =
      ricciTensor g x (ricEndoRaisedFib g x v) w := by
  rw [ricciQuadAt_apply, ricciEnd_eq_raised, metricRicciAt_apply_eq_ricciTensor]

omit [I.Boundaryless] in
theorem quad_eigen (g : SmoothRiemannianMetric I M) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℝ (TangentSpace I x))
    (ρ : ι → ℝ) (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hd : ∀ i, ricEndoRaisedFib g x (e i) = ρ i • e i) (i j : ι) :
    ricciQuadraticAt e identityInvMetric (metricRicciAt g x) i j =
      ricciQuadAt g (metricRicciAt g x) (vec2 (e i) (e j)) := by
  have hdiag (k : ι) : metricRicciAt g x (vec2 (e i) (e k)) = if i = k then ρ i else 0 := by
    rw [metricRicciAt_apply_eq_ricciTensor, ← inner_ricEndoRaisedFib, hd,
      map_smul, smul_apply, he, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [ricciQuadAt_eq, hd, map_smul, smul_apply, smul_eq_mul,
    ← metricRicciAt_apply_eq_ricciTensor]
  simp only [ricciQuadraticAt, raisedSecondCompAt, hdiag, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [identityInvMetric, diagonalInvMetric, ite_mul, hdiag, mul_ite]

theorem geometric_reaction (S : SolutionFamily (I := I) (M := M)) (t : ℝ)
    (hk : IsKahler (S.metric t) J) (x : M) (hb : BKAt (S.metric t) J x) :
    ricciReactAt S t x =
      (2 : ℝ) • curvatureRicciContractionAt (S.metric t) x -
      (2 : ℝ) • ricciQuadAt (S.metric t) (metricRicciAt (S.metric t) x) := by
  obtain ⟨e,ρ,he,hd,_,_⟩ := hk.ricci_eigenframe x hb
  have hi := metricInverseInBasis_identity_of_orthonormal (S.metric t) e he
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  refine Module.Basis.ext_multilinear (fun _ : Fin 2 => e) ?_
  intro p
  have hp : (fun i => e (p i)) = vec2 (e (p 0)) (e (p 1)) := by
    funext i
    fin_cases i <;> rfl
  rw [hp]
  change (ricciReactAt S t x) (vec2 (e (p 0)) (e (p 1))) =
    ((2 : ℝ) • curvatureRicciContractionAt (S.metric t) x -
      (2 : ℝ) • ricciQuadAt (S.metric t) (metricRicciAt (S.metric t) x)) (vec2 (e (p 0)) (e (p 1)))
  change _ = 2 * curvatureRicciContractionAt (S.metric t) x (vec2 (e (p 0)) (e (p 1))) -
    2 * ricciQuadAt (S.metric t) (metricRicciAt (S.metric t) x) (vec2 (e (p 0)) (e (p 1)))
  rw [actualReact_comp S t x e identityInvMetric hi, curvatureRicciContractionAt_eq_neg_rm04RicciContractionAt
    (S.metric t) x e he, ← quad_eigen _ x e ρ he hd]
  rw [mul_neg, neg_mul]
  rfl

end AncientKRF

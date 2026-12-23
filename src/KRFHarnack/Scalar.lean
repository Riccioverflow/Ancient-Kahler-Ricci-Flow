import KRFHarnack.Contact
import KRFAdvanced.Ricci

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Harnack
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable (S : SolutionFamily (I := I) (M := M)) (q : HarnackClock)
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
variable {D : RealTimeInterval}

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

/-- The sign corresponds to W wedged with V. Replacing V by −V
recovers the plus sign in the usual scalar Harnack inequality. -/
def scalarTest (x : M) (v : TangentSpace I x) : ℝ :=
  deriv (fun s => S.scalar s x) q.time + S.scalar q.time x / q.elapsed -
    2 * differential1FormFun (I := I) (S.scalar q.time) x (fun _ : Fin 1 => v) +
    2 * ricciTensor (S.metric q.time) x v v

theorem trace_test (hs : IsSolutionOn S D) (ht : q.time ∈ D.regular)
    (h : IsKahler (S.metric q.time) J) (x : M)
    (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (he : ∀ i j, (S.metric q.time).inner x (e i) (e j) = if i = j then 1 else 0)
    (v : TangentSpace I x) :
    ∑ i, (blocks S q h x).test (e i) v = scalarTest S q x v / 2 := by
  let g := S.metric q.time
  have hi := metricInverseInBasis_of_orthonormal g e he
  have hK (i) : paperRm g x (e i) v (e i) v = paperRm g x v (e i) v (e i) := by
    have a := (h.identities x).skew (e i) v (e i) v
    have b := (h.identities x).pair v (e i) (e i) v
    have c := (h.identities x).skew (e i) v v (e i)
    exact a.trans ((congrArg Neg.neg (b.trans c)).trans (neg_neg _))
  have htK : (∑ i, kForm g x (e i) v (e i) v) = ricciTensor g x v v := by
    simp only [kForm_eval,hK,sectional_trace g x v e he,metricRicciAt_apply_eq_ricciTensor]
  have htP := hamiltonPAt_first_trace g e _ hi v
  have hfun : (fun p => metricScalarAt g p) = S.scalar q.time := by
    funext y
    simp [g, metricScalarAt, SolutionFamily.scalar_apply, SolutionFamily.ricciAt]
  rw [hfun] at htP
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at htP
  have htM := hamiltonMAt_metricTrace_eq S hs q ht x
  rw [metricTracePair0SAt_eq_sum_basis g e _ hi] at htM
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at htM
  change (∑ i, (mForm q g x (e i) (e i) + 2 * pForm g x (e i) v (e i) +
      kForm g x (e i) v (e i) v)) = _
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,htK]
  simp only [pForm_eval,mForm_eval]
  rw [htP,htM]
  unfold scalarTest g
  ring

end Harnack
end AncientKRF

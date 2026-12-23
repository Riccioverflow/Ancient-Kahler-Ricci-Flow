import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.TowerHeatBound
import DifferentialGeometry.Geometry.Operator.CovariantTensor
import DifferentialGeometry.Geometry.Operator.Laplacian.Rough

/-! # Two-sided control of the time derivative of the curvature jets -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Parabolic (towerReactionSum)
namespace AncientKRF
namespace Paper
namespace Frequency

set_option maxHeartbeats 1850000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable [I.Boundaryless]
variable [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M]
variable [T2Space M] [BoundarylessManifold I M]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}


/-- The two-sided form of the norm evolution needed in the frequency
inequality. Adapted from the proof of DG's towerHeatBoundOn_of_solution
and nablaKNormHeatAt to retain the tensor Laplacian before taking a bound. -/
theorem jet_derivative (S : SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (k : ℕ) (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (x : M) :
    ∃ r, HasDerivWithinAt (fun s => nablaKRm04NormSqIntrinsic S k s x)
      (2 * inner0S (S.metric t) x (4+k)
        (roughLap0SField (S.metric t)
          (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S t k) x)
        (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S t k x) + r)
      D.carrier (t : ℝ) ∧
      |r| ≤ towerReactionSum (nablaKRm04NormSqIntrinsic S)
        (rmTowerCost (Module.finrank ℝ E) k) k (t : ℝ) x := by
  classical
  let Idx := Fin (Module.finrank Real E)
  obtain ⟨T, hTcost, hpoint⟩ := rmResidual_cost (I := I) S hS k t
  obtain ⟨basis, horth, hcompDt⟩ := hpoint x
  let gInv : Real → Idx → Idx → Real := fun r =>
    Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) (S.metric r) x basis
  have hinv : ∀ r : Real,
      Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (S.metric r) x basis (gInv r) := by
    intro r
    simpa only [gInv] using
      Metric.TensorInner.Cotangent.basisInvMetric_isInverse (I := I) (S.metric r) x basis
  have hinvId : Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (S.metric (t : Real)) x basis
      (Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) :=
    Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_identity_of_orthonormal
      (I := I) (S.metric (t : Real)) basis horth
  have hgInv : gInv (t : Real) = Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx) :=
    Metric.TensorInner.Cotangent.MetricInverseInBasis.unique (I := I) (S.metric (t : Real)) x basis _ _
      (hinv (t : Real)) hinvId
  let ric : Idx → Idx → Real := fun i j =>
    S.ricciAt (t : Real) x (vec2 (I := I) (basis i) (basis j))
  have hgInvDt : ∀ i j : Idx,
      HasDerivWithinAt (fun r : Real => gInv r i j)
        (2 * (∑ p : Idx, ∑ q : Idx,
          gInv (t : Real) i p * gInv (t : Real) j q * ric p q))
        D.carrier (t : Real) := by
    intro i j
    let gdot : Idx → Idx → Real := fun p q => (-2 : Real) * ric p q
    have hraw : HasDerivAt (fun r : Real => gInv r i j)
        (-(∑ p : Idx, ∑ q : Idx,
          gInv (t : Real) i p * gdot p q * gInv (t : Real) q j)) (t : Real) := by
      simpa only [gInv] using
        hasDerivAt_basisInvMetric (I := I) (fun r => S.metric r) gdot basis
          (fun p q => by
            change HasDerivAt
              (fun r => (S.metric r).inner x (basis p) (basis q))
              ((-2 : Real) * S.ricciAt (t : Real) x
                (vec2 (I := I) (basis p) (basis q))) (t : Real)
            exact metricDerivAt (I := I) S hS t x (basis p) (basis q)) i j
    have hterm :
        (∑ p : Idx, ∑ q : Idx,
          gInv (t : Real) i p * gdot p q * gInv (t : Real) q j) =
          ∑ p : Idx, ∑ q : Idx, (-2 : Real) *
            (gInv (t : Real) i p * gInv (t : Real) j q * ric p q) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [gInv]
      rw [Metric.TensorInner.Cotangent.basisInvMetric_symm (I := I) (S.metric (t : Real)) x basis q j]
      dsimp only [gdot]
      ring
    have hfactor :
        (∑ p : Idx, ∑ q : Idx, (-2 : Real) *
          (gInv (t : Real) i p * gInv (t : Real) j q * ric p q)) =
          (-2 : Real) * (∑ p : Idx, ∑ q : Idx,
            gInv (t : Real) i p * gInv (t : Real) j q * ric p q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
    apply (hraw.congr_deriv ?_).hasDerivWithinAt
    rw [hterm, hfactor]
    ring
  let Tdot : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (4 + k) x :=
    metricTrace0S2TensorInBasis (I := I) basis (Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))
        (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2) x) + T x
  have hT : ∀ I0 : Fin (4 + k) → Idx,
      HasDerivWithinAt
        (fun r : Real => tensor0SComponent (I := I)
          (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S r k x) (fun i => basis i) I0)
        (tensor0SComponent (I := I) Tdot (fun i => basis i) I0)
        D.carrier (t : Real) := by
    intro I0
    simpa only [Tdot] using hcompDt I0
  have hst (j : Nat) : stNormSq (I := I) S (t : Real) j x basis =
      nablaKRm04NormSqIntrinsic (I := I) S j (t : Real) x := by
    simpa only [stNormSq, nablaKRm04NormSqIntrinsic] using
      (compNormSqMulti_orthoBasis_eq_normSq0S (I := I)
        (S.metric (t : Real)) basis horth
        (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) j x))
  have hresid : ∀ m : Fin (4 + k) → Idx,
      |tensor0SComponent (I := I)
          (Tdot - metricTrace0S2TensorInBasis (I := I) basis (gInv (t : Real))
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2) x))
          (fun i => basis i) m| ≤
        rmResidualCost (Module.finrank Real E) k *
          ∑ j ∈ Finset.range (k + 1),
            Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S j (t : Real) x) *
            Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S (k - j) (t : Real) x) := by
    intro m
    have hcancel :
        Tdot - metricTrace0S2TensorInBasis (I := I) basis (gInv (t : Real))
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2) x) = T x := by
      rw [hgInv]
      dsimp only [Tdot]
      abel
    rw [hcancel]
    simpa only [hst, tensor0SComponent_apply] using
      hTcost.bound x basis (by
        simpa only [Metric.SolutionBasic.SolutionFamily.family_metric] using horth) m
  have hlevel : TensorField.Coordinates.compNormSqMulti (fun I0 : Fin (4 + k) → Idx =>
      tensor0SComponent (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) k x)
        (fun i => basis i) I0) ≤
      nablaKRm04NormSqIntrinsic (I := I) S k (t : Real) x := by
    exact le_of_eq (by
      simpa only [tensor0SComponent_apply, nablaKRm04NormSqIntrinsic] using
        (compNormSqMulti_orthoBasis_eq_normSq0S (I := I)
          (S.metric (t : Real)) basis horth
          (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) k x)))
  have hRic : ∀ p q : Idx, |ric p q| ≤
      (Fintype.card Idx : Real) *
        Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S 0 (t : Real) x) := by
    intro p q
    change |metricRicciAt (I := I) (S.metric (t : Real)) x
        (vec2 (I := I) (basis p) (basis q))| ≤
      (Fintype.card (Fin (Module.finrank ℝ E)) : Real) *
        Real.sqrt (normSq0S (I := I) (S.metric (t : Real)) x 4
          (metricRm04At (I := I) (S.metric (t : Real)) x))
    exact metricRicciComp_le (I := I) (g := S.metric (t : Real))
      basis horth p q
  have hdt :=
    hasDerivWithinAt_normSq0S_of_metric_variation (I := I)
      (s := 4 + k) (x := x) (u := D.carrier) (t := (t : Real))
      (g := fun r : Real => S.metric r)
      (gInv := gInv)
      (gInvDt := fun i j => 2 * (∑ p : Idx, ∑ q : Idx,
        gInv (t : Real) i p * gInv (t : Real) j q * ric p q))
      (ric := ric)
      (T := fun r : Real => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S r k x)
      (Tdt := fun I0 =>
        tensor0SComponent (I := I) Tdot (fun i => basis i) I0)
      (Tdot := Tdot)
      (basis := basis)
      hinv hgInvDt hT (fun I0 => rfl) (fun i j => rfl)
  have hreact0 := nablaKReactionAt_le (I := I) S (t : Real) x basis
    (gInv (t : Real)) ric Tdot
    (nablaKRm04NormSqIntrinsic (I := I) S)
    horth hgInv hlevel hRic
    (rmResidualCost (Module.finrank Real E) k) hTcost.nonneg hresid
  have hreact : |nablaKReactionAt (I := I) S k (t : Real) x basis
      (gInv (t : Real)) ric Tdot| ≤
      towerReactionSum (M := M) (nablaKRm04NormSqIntrinsic (I := I) S)
        (rmTowerCost (Module.finrank Real E) k) k (t : Real) x := by
    simpa only [rmTowerCost, Idx, Fintype.card_fin] using hreact0
  refine ⟨_,?_,hreact⟩
  apply hdt.congr_deriv
  have he : metricTrace0S2TensorInBasis basis (gInv (t : ℝ))
      (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S t (k+2) x) =
      roughLap0SField (S.metric t)
        (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S t k) x := by
    change _ = metricTraceFirstTwo0STensor (S.metric t)
      (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S t (k+2) x)
    ext v
    rw [metricTraceFirstTwo0STensor_apply,metricTrace0S2TensorInBasis_apply]
    exact metricTrace0S2InBasis_eq_metricTrace _ _ _ (hinv _) _ _
  rw [nablaKReactionAt,he]
  simp only [inner0S, DifferentialGeometry.Geometry.Metric.MetricFiberData.inner, map_sub, LinearMap.sub_apply]
  ring

end Frequency

end Paper
end AncientKRF
end

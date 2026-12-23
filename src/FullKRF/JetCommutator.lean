import FullKRF.JetDerivative

/-! # Commuting the tensor Laplacian past one derivative of the curvature -/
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


open DifferentialGeometry.Geometry.Metric.Family (nablaKRm04Field)
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates (identityInvMetric)

/-- Cost of moving the rough Laplacian from a curvature derivative of order
k+1 to the preceding derivative. -/
def commCost (d k : ℕ) : ℝ :=
  2 * Real.sqrt (Fintype.card (Fin (4 + (k+1)) → Fin d) : ℝ) *
    (((4 + (k+1) : ℕ) : ℝ) * (d : ℝ)^2 + commStarCost d k)

/-- The scalar reaction estimate with zero metric variation bounds the
pairing of the commutator with the next curvature derivative. -/
theorem commutator (S : SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (k : ℕ) (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (x : M) :
    |2 * inner0S (S.metric t) x (4+(k+1))
      (roughLap0SField (S.metric t) (nablaKRm04Field S t (k+1)) x -
       metricNabla0S (S.metric t) (roughLap0SField (S.metric t) (nablaKRm04Field S t k)) x)
      (nablaKRm04Field S t (k+1) x)| ≤
      towerReactionSum (nablaKRm04NormSqIntrinsic S)
        (commCost (Module.finrank ℝ E) k) (k+1) (t : ℝ) x := by
  classical
  let Idx := Fin (Module.finrank ℝ E)
  obtain ⟨_,_,hpoint⟩ := rmResidual_cost S hS k t
  obtain ⟨basis,horth,_⟩ := hpoint x
  let q := k+1
  let U := roughLap0SField (S.metric t) (nablaKRm04Field S t q) x -
    metricNabla0S (S.metric t) (roughLap0SField (S.metric t) (nablaKRm04Field S t k)) x
  let Z := metricTrace0S2TensorInBasis basis identityInvMetric (nablaKRm04Field S t (q+2) x)
  have hc := commStarField_cost (Idx := Idx) S t k
  have hst (j : Nat) : stNormSq (I := I) S (t : Real) j x basis =
      nablaKRm04NormSqIntrinsic (I := I) S j (t : Real) x := by
    simpa only [stNormSq, nablaKRm04NormSqIntrinsic] using
      (compNormSqMulti_orthoBasis_eq_normSq0S (I := I)
        (S.metric (t : Real)) basis horth
        (nablaKRm04Field (I := I) S (t : Real) j x))
  have hresid (m : Fin (4+q) → Idx) :
      |tensor0SComponent (I := I) (U + Z - Z) (fun i => basis i) m| ≤
        commStarCost (Fintype.card Idx) k *
          ∑ j ∈ Finset.range (q+1), Real.sqrt (nablaKRm04NormSqIntrinsic S j t x) *
            Real.sqrt (nablaKRm04NormSqIntrinsic S (q-j) t x) := by
    have he : tensor0SComponent (I := I) U (fun i => basis i) m =
        tensor0SComponent (I := I) (commStarField S t k x) (fun i => basis i) m :=
      commStarField_spec S t k x basis horth m
    rw [add_sub_cancel_right,he]
    simpa only [hst, tensor0SComponent_apply] using hc.bound x basis horth m
  have hlevel : TensorField.Coordinates.compNormSqMulti (fun I0 : Fin (4 + q) → Idx =>
      tensor0SComponent (I := I) (nablaKRm04Field (I := I) S (t : Real) q x)
        (fun i => basis i) I0) ≤
      nablaKRm04NormSqIntrinsic (I := I) S q (t : Real) x := by
    exact le_of_eq (by
      simpa only [tensor0SComponent_apply, nablaKRm04NormSqIntrinsic] using
        (compNormSqMulti_orthoBasis_eq_normSq0S (I := I)
          (S.metric (t : Real)) basis horth
          (nablaKRm04Field (I := I) S (t : Real) q x)))
  have hRic (_i _j : Idx) : |(0:ℝ)| ≤ (Fintype.card Idx : ℝ) *
      Real.sqrt (nablaKRm04NormSqIntrinsic S 0 t x) := by rw [abs_zero]; positivity
  have he := nablaKReactionAt_le S (t : ℝ) x basis identityInvMetric (fun _ _ => 0)
    (U+Z) (nablaKRm04NormSqIntrinsic S) horth rfl hlevel hRic
    (commStarCost (Fintype.card Idx) k) hc.nonneg hresid
  simpa only [nablaKReactionAt,metricVariationContract,mul_zero,Finset.sum_const_zero,
    zero_mul,zero_add,Z,add_sub_cancel_right,commCost,Idx,Fintype.card_fin] using he

end Frequency

end Paper
end AncientKRF
end

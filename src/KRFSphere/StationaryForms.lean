import KRFSphere.Stationary
import KRFSplitting.LowerLap

/-! # The stationary rank principle in terms of the lowered form -/
noncomputable section
open Bundle Set CovariantDerivative Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open PositiveSystem

namespace AncientKRF.RankMP

set_option maxHeartbeats 1100000

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

variable [I.Boundaryless] [ConnectedSpace M]


open DifferentialGeometry.Geometry.Connection.HomBundle.General

theorem stationary_forms (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hc : cov.IsMetricCompatible)
    (A : ∀ x, V x →L[ℝ] V x)
    (ha : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] F) x (A x)))
    (hsym : ∀ x v w, ⟪A x v,w⟫ = ⟪v,A x w⟫)
    (hpos : ∀ x v, 0 ≤ ⟪A x v,v⟫)
    (Z : ∀ x, TangentSpace I x)
    (hz : Continuous (fun x => (TotalSpace.mk' E x (Z x) : TangentBundle I M)))
    (Q : ∀ x, ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V x) ℝ)
    (hq : ∀ x m, Q x m = ⟪A x (m 0), m 1⟫)
    (hl : ∀ x v, rawBundleConnLap g (cov.multilinear 2) Q x (fun _ => v) +
        (cov.multilinear 2) Q x (Z x) (fun _ => v) ≤ Q x (fun _ => v)) :
    (∀ x y, Module.finrank ℝ (A x).range = Module.finrank ℝ (A y).range) ∧
    IsCovariantlyInvariantSubmoduleFamily cov (fun x => (A x).ker) := by
  refine stationary g cov hc ⟨A,ha⟩
    (fun x => (ContinuousLinearMap.isPositive_iff _).mpr ⟨hsym x,hpos x⟩) Z hz ?_
  intro x v
  have h := hl x v
  have he : Q = fun y => Lowering.lower (A y) := funext fun y =>
    ContinuousMultilinearMap.ext (hq y)
  rw [he,Lowering.lower_laplacian hc g A (ha.of_le (by simp)) x,
    Lowering.lower_derivative hc A (ha.of_le (by simp)) x (Z x)] at h
  rw [add_apply,inner_add_left]
  exact h

end AncientKRF.RankMP
end

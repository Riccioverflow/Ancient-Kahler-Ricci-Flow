import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.SystemSource
import DifferentialGeometry.Analysis.Elliptic.EndomorphismKernel

/-! # Parallel kernel for an elliptic system with drift
Regard the section as a stationary solution with affine reaction B(x) − A.
The rank maximum principle does not require compactness or a global drift bound.
-/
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

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection.HomBundle.General

theorem stationary (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hc : cov.IsMetricCompatible)
    (A : Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯)
    (ha : ∀ z, (A z).IsPositive) (Z : ∀ x, TangentSpace I x)
    (hz : Continuous (fun x => (TotalSpace.mk' E x (Z x) : TangentBundle I M)))
    (hl : ∀ x v, ⟪(rawBundleEndomorphismConnLap g cov (fun y => A y) x +
      homBundleCovariantDerivativeGen I M F V F V cov cov (fun y => A y) x (Z x)) v,v⟫ ≤
        ⟪A x v,v⟫) :
    (∀ x y, Module.finrank ℝ (A x).range = Module.finrank ℝ (A y).range) ∧
    IsCovariantlyInvariantSubmoduleFamily cov (fun x => (A x).ker) := by
  let L := fun x => rawBundleEndomorphismConnLap g cov (fun y => A y) x +
    homBundleCovariantDerivativeGen I M F V F V cov cov (fun y => A y) x (Z x)
  let R := fun (_ : ℝ) (x : M) (T : V x →L[ℝ] V x) => A x - L x - T
  have hn (q : ℝ) (_ : q ∈ Ioo 0 2) (x : M) : satisfiesNullEigenvectorCondition (R q x) := by
    intro T _ v hv
    simp only [R, sub_apply, hv, sub_zero, inner_sub_left]
    exact sub_nonneg.mpr (hl x v)
  have hr (x y : M) : Module.finrank ℝ (A x).range ≤ Module.finrank ℝ (A y).range := by
    refine finrank_range_le_at_later_time_of_contMDiffOn (I := I)
      (fun _ => g) (fun _ => cov) (T := 2) (g.contMDiff.comp contMDiff_snd).contMDiffOn
      (fun _ _ => inferInstance) (fun _ _ => hc) (fun _ => A) (fun _ _ => ha)
      (A.contMDiff.continuous.comp continuous_snd).continuousOn
      (fun _ => Z) (hz.comp continuous_snd).continuousOn R hn ?_ ?_
      (s := 0) (t := 1) le_rfl zero_lt_one one_lt_two x y
    · intro s t _ _ _ K _ r _
      refine ⟨1,zero_le_one,?_⟩
      intro q _ z _ D B _ _ _ _
      dsimp only [R]
      rw [sub_sub_sub_cancel_left,norm_sub_rev,one_mul]
    · intro q _ z
      change HasDerivAt (fun _ => A z) (L z + (A z - L z - A z)) q
      rw [show L z + (A z - L z - A z) = 0 by abel]
      exact hasDerivAt_const q _
  refine ⟨fun x y => le_antisymm (hr x y) (hr y x),?_⟩
  apply kernel_isCovariantlyInvariant_of_laplacian_add_drift_nonpos_on_kernel g cov hc A ha Z
  intro x v hv
  simpa only [hv,inner_zero_left] using hl x v

end AncientKRF.RankMP
end

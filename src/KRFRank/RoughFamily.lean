import KRFRank.FamilyComponents
import DifferentialGeometry.Geometry.Operator.RoughLaplacian.Commutator

/-! # Joint continuity of the rough Laplacian of a fixed covariant tensor -/
noncomputable section

open Set Filter Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Coordinates
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Metric.Family
open scoped Manifold ContDiff BigOperators Topology

namespace AncientKRF.TwoPlanes
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]


open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.MetricTrace
local notation "Idx" => Fin (Module.finrank ℝ E)

theorem rough_family {D : Analysis.TimeInterval.RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {r : ℕ} (B : TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) ∞ r) :
    tensor0SFamilyContinuousOnSet r D.regular
      (fun t x => roughLap0SField (g t) B x) := by
  have hmetric : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (D.regular ×ˢ (Set.univ : Set M)) := by
    intro p hp
    exact (hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt
  have hgram := chartGramMatrix_joint_contMDiffOn g D.regular hmetric
  apply family_of_components
  intro p n
  let inv (q : ℝ × M) (i j : Idx) :=
    MetricCompatibility.inverseMetricFlatModelInChartComponent (g q.1) p i j (extChartAt I p q.2)
  let frame := coordinateFrameAt (I := I) p
  let comp (i j : Idx) (q : ℝ × M) := iterCov (g q.1) r B 2 q.2
    (frameTuple frame q.2 (Fin.cons i (Fin.cons j n)))
  have he : ContinuousOn (fun q => ∑ i, ∑ j, inv q i j * comp i j q)
      (D.regular ×ˢ chartLeviCivitaGoodSet (I := I) p) := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    exact (DifferentialGeometry.Geometry.Metric.inverseComponents_contMDiffOn g D.regular hgram
      p i j).continuousOn.mul (regular_components hg B p 2 (Fin.cons i (Fin.cons j n))).continuousOn
  apply he.congr
  intro q hq
  have hx := chartLeviCivitaGoodSet_mem_baseSet hq.2
  change metricTraceFirstTwoField (g q.1) (iterCov (g q.1) r B 2) q.2 (frameTuple frame q.2 n) = _
  rw [metricTraceFirstTwoField_apply_basis (g q.1) _ _
    (coordinateFrameAtBasis (I := I) p hx) (inv q) (MetricCompatibility.gInvBasisAt (g q.1) p hx)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold comp
  rw [coordinateFrameAt_basis_apply,coordinateFrameAt_basis_apply]
  congr 2
  funext k
  refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun m => ?_) l) k <;> simp [frameTuple,frame]


end AncientKRF.TwoPlanes
end

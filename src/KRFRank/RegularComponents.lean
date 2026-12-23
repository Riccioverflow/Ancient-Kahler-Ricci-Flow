import DifferentialGeometry.Geometry.Metric.Family.CovariantDerivativeBounds

/-! # Joint regularity of components of iterated derivatives of a fixed tensor

Adapted from DifferentialGeometry/Geometry/Metric/Family/CovariantDerivativeBounds.lean
(Apache-2.0, see DifferentialGeometry-LICENSE and DifferentialGeometry-NOTICE).
We keep the individual components before contraction to compute the rough Laplacian.
-/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

private theorem tensor_iterCov_components_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (hJ : UniqueDiffOn ℝ J)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => Metric.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    {r : ℕ} (A : TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) ∞ r)
    (x₀ : M) (k : ℕ) (n : Fin (r + k) → CoordinateIdx (𝕜 := ℝ) E) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => iterCov (g p.1) r A k p.2
        (frameTuple (coordinateFrameAt (I := I) x₀) p.2 n))
      (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
  have hsub : chartLeviCivitaGoodSet (I := I) x₀ ⊆ coordinateFrameSet (I := I) x₀ :=
    fun _ hx => chartLeviCivitaGoodSet_mem_baseSet hx
  have hbase : ∀ n : Fin r → CoordinateIdx (𝕜 := ℝ) E,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => frameComp0S A (coordinateFrameAt (I := I) x₀) p.2 n)
        (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
    intro n p hp
    have hx : p.2 ∈ coordinateFrameSet (I := I) x₀ :=
      chartLeviCivitaGoodSet_mem_baseSet hp.2
    have he := DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.contMDiffAt_section_apply
      (T := fun y : M => A y) (A.contMDiff p.2)
      (fun a : Fin r => coordinateFrameAt (I := I) x₀ (n a))
      (fun a => (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
        (coordinateFrameSet_open (I := I) x₀) hx (n a))
    exact (he.comp p contMDiffAt_snd).contMDiffWithinAt
  have hc := DifferentialGeometry.Geometry.Metric.Convergence.iterCovComp_joint_contMDiffOn J (chartLeviCivitaGoodSet (I := I) x₀)
    (chartLeviCivitaGoodSet_isOpen (I := I) x₀) (coordinateFrameAt (I := I) x₀)
    (fun i => ((coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffOn i).mono hsub)
    (fun t x => Connection.christoffelSymbolInFrame (leviCivitaConnection (g t))
      (coordinateFrameAt (I := I) x₀) (coordinateFrameAt_isLocalFrame_one (I := I) x₀) x)
    (fun _ => frameComp0S A (coordinateFrameAt (I := I) x₀))
    (fun i j l => _root_.DifferentialGeometry.Geometry.Metric.connectionComponents_contMDiffOn g J hgram hJ x₀ i j l)
    hbase k n
  apply hc.congr
  intro p hp
  exact (DifferentialGeometry.Geometry.Metric.Convergence.iterCovComp_eq_iterCov (g p.1) A (coordinateFrameAt (I := I) x₀)
    (coordinateFrameAt_isLocalFrame_one (I := I) x₀) (coordinateFrameSet_open (I := I) x₀)
    k (hsub hp.2) n).symm

theorem regular_components
    {D : Analysis.TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn (I := I) (M := M) D g)
    {r : ℕ} (A : TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) ∞ r)
    (x₀ : M) (k : ℕ) (n : Fin (r+k) → CoordinateIdx (𝕜 := ℝ) E) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => iterCov (g p.1) r A k p.2
        (frameTuple (coordinateFrameAt (I := I) x₀) p.2 n))
      (D.regular ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
  have hmetric : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (D.regular ×ˢ (Set.univ : Set M)) := by
    intro p hp
    exact (hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt
  have hgram := chartGramMatrix_joint_contMDiffOn g D.regular hmetric
  exact tensor_iterCov_components_contMDiffOn g D.regular D.regular_isOpen.uniqueDiffOn
    hgram A x₀ k n


end AncientKRF.TwoPlanes
end

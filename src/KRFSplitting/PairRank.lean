import KRFSplitting.WeakDeriv
import KRFSplitting.Kernel

/-! # Applying the rank argument from the pairing form of the heat equation. -/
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

theorem from_pairings (g : ℝ → SmoothRiemannianMetric I M)
    (cov : ℝ → CovariantDerivative I F V)
    (A : ℝ → ∀ x, V x →L[ℝ] V x)
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))))
    (hs : ∀ t, ContMDiffCovariantDerivative (cov t) ∞)
    (hc : ∀ t, (cov t).IsMetricCompatible)
    (ha : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun p : ℝ × M => (TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))))
    (hsym : ∀ t x v w, ⟪A t x v,w⟫ = ⟪v,A t x w⟫)
    (hpos : ∀ t x v, 0 ≤ ⟪A t x v,v⟫)
    (C : ℝ → ∀ x, V x → V x → ℝ)
    (hC : ∀ t x v, 0 ≤ C t x v v)
    (hd : ∀ t x v w, HasDerivAt (fun s => ⟪A s x v,w⟫)
      (⟪rawBundleEndomorphismConnLap (g t) (cov t) (A t) x v,w⟫ + C t x v w) t) :
    PositiveHeat g cov A := by
  refine ⟨hg,hs,hc,?_,ha,?_⟩
  · intro t x
    exact (ContinuousLinearMap.isPositive_iff _).mpr ⟨hsym t x,hpos t x⟩
  · intro t x
    let _ : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
    obtain ⟨B,d,hb⟩ := Moving.operator_deriv (A := fun s => A s x)
      (rawBundleEndomorphismConnLap (g t) (cov t) (A t) x) (C := C t x) (hd t x)
    exact ⟨B,fun v => (hb v v).symm ▸ hC t x v,d⟩

end AncientKRF.RankMP

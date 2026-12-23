import KRFSplitting.PairRank
import KRFSplitting.LowerLap

/-! # From a nonnegative source for covariant forms to a positive endomorphism system. -/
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

theorem from_forms (g : ℝ → SmoothRiemannianMetric I M)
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
    (Q : ℝ → ∀ x, ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V x) ℝ)
    (hq : ∀ t x m, Q t x m = ⟪A t x (m 0), m 1⟫)
    (hd : ∀ t x (v w : V x), HasDerivAt (fun s => Q s x (fun i : Fin 2 => if i = 0 then v else w))
      (rawBundleConnLap (g t) ((cov t).multilinear 2) (Q t) x (fun i : Fin 2 => if i = 0 then v else w) + C t x v w) t) :
    PositiveHeat g cov A := by
  apply from_pairings g cov A hg hs hc ha hsym hpos C hC
  intro t x v w
  let _ : ContMDiffCovariantDerivative (cov t) ∞ := hs t
  have hslice : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] F) x (A t x)) :=
    ha.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
  have hl := Lowering.lower_laplacian (hc t) (g t) (A t) (hslice.of_le (by simp)) x
  have he : ∀ s, Q s = fun y => Lowering.lower (A s y) := by
    intro s
    funext y
    exact ContinuousMultilinearMap.ext (hq s y)
  have d := hd t x v w
  simp_rw [he] at d
  rw [hl] at d
  exact d

end AncientKRF.RankMP

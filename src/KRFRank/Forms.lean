import KRFRank.Principle

/-! # Positive heat system from an evolution equation on covariant forms for t < 0 -/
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

theorem past_forms (g : ℝ → SmoothRiemannianMetric I M)
    (cov : ℝ → CovariantDerivative I F V)
    (A : ℝ → ∀ x, V x →L[ℝ] V x)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (Iic 0 ×ˢ univ))
    (hs : ∀ t, ContMDiffCovariantDerivative (cov t) ∞)
    (hc : ∀ t ≤ 0, (cov t).IsMetricCompatible)
    (ha : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun p : ℝ × M => (TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))) (Iic 0 ×ˢ univ))
    (hslice : ∀ t, ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] F) x (A t x)))
    (hsym : ∀ t ≤ 0, ∀ x v w, ⟪A t x v,w⟫ = ⟪v,A t x w⟫)
    (hpos : ∀ t ≤ 0, ∀ x v, 0 ≤ ⟪A t x v,v⟫)
    (C : ℝ → ∀ x, V x → V x → ℝ)
    (hC : ∀ t ≤ 0, ∀ x v, 0 ≤ C t x v v)
    (Q : ℝ → ∀ x, ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V x) ℝ)
    (hq : ∀ t ≤ 0, ∀ x m, Q t x m = ⟪A t x (m 0), m 1⟫)
    (hd : ∀ t < 0, ∀ x (v w : V x), HasDerivAt (fun s => Q s x (fun i : Fin 2 => if i = 0 then v else w))
      (rawBundleConnLap (g t) ((cov t).multilinear 2) (Q t) x (fun i : Fin 2 => if i = 0 then v else w) + C t x v w) t) :
    PastHeat g cov A := by
  refine ⟨hg,hs,hc,?_,ha,hslice,?_⟩
  · intro t ht x
    exact (ContinuousLinearMap.isPositive_iff _).mpr ⟨hsym t ht x,hpos t ht x⟩
  intro t ht x
  let _ : ContMDiffCovariantDerivative (cov t) ∞ := hs t
  let _ : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  have hl := Lowering.lower_laplacian (hc t ht.le) (g t) (A t) ((hslice t).of_le (by simp)) x
  have he (s : ℝ) (hs : s ≤ 0) : Q s = fun y => Lowering.lower (A s y) := by
    funext y
    exact ContinuousMultilinearMap.ext (hq s hs y)
  have d (v w : V x) : HasDerivAt (fun s => ⟪A s x v,w⟫)
      (⟪rawBundleEndomorphismConnLap (g t) (cov t) (A t) x v,w⟫ + C t x v w) t := by
    have hh := hd t ht x v w
    rw [he t ht.le,hl] at hh
    apply hh.congr_of_eventuallyEq
    filter_upwards [Iic_mem_nhds ht] with s h
    rw [he s h]
    rfl
  obtain ⟨B,b,hb⟩ := Moving.operator_deriv (A := fun s => A s x)
    (rawBundleEndomorphismConnLap (g t) (cov t) (A t) x) (C := C t x) d
  exact ⟨B,fun v => (hb v v).symm ▸ hC t ht.le x v,b⟩

end AncientKRF.RankMP
end

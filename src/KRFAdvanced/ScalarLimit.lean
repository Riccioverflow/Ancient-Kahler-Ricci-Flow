import KRFExperiment.Sequence

/-! # Passing the two-sided scalar bound through a pointed limit -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry

namespace AncientKRF.Blowups
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow I M} {J : TangentJ I M} {κ A : ℝ}

theorem scalar_of_convergence (B : Blowups F J κ A)
    {X : Type*} (p : X) (R : ℝ → X → ℝ) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (φ : ℕ → X → M) (hp : ∀ i, φ i p = B.center (σ i)) (ha : 0 < A)
    (lim : ∀ s : ℝ, |s| < A → ∀ x : X,
      Tendsto (fun i => (B.term (σ i)).scalar s (φ i x)) atTop (𝓝 (R s x))) :
    R 0 p = 1 ∧ ∀ s : ℝ, |s| < A → ∀ x, 0 ≤ R s x ∧ R s x ≤ 1 := by
  constructor
  · apply tendsto_nhds_unique (lim 0 (by simpa using ha) p)
    apply tendsto_const_nhds.congr'
    refine Eventually.of_forall fun i => ?_
    exact (B.window (σ i)).base.symm.trans (congrArg ((B.term (σ i)).scalar 0) (hp i).symm)
  · intro s hs x
    have ub : Tendsto (fun i => 1 + tolerance (σ i)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, add_zero] using
        (tolerance_zero.comp hσ.tendsto_atTop).const_add 1
    have bd (i : ℕ) := (B.window (σ i)).scalar s
      (hs.le.trans (le_add_of_nonneg_right (by positivity))) (φ i x)
    exact ⟨ge_of_tendsto (lim s hs x) (Eventually.of_forall fun i => (bd i).1),
      le_of_tendsto_of_tendsto (lim s hs x) ub (Eventually.of_forall fun i => (bd i).2)⟩

end AncientKRF.Blowups
end

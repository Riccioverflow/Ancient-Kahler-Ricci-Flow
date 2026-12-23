import KRFAdvanced.Hamilton

/-!
# A single sequence for all finite windows

Given any subsequence of the original rescalings, remove finitely many
terms to obtain uniform estimates on the next prescribed interval.
This permits iteration of fixed-window compactness. It does not identify
the limits on overlapping time intervals.
-/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations

universe u
namespace AncientKRF

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {J : TangentJ I M} {κ A : ℝ}

theorem NormalizedWindow.restrict {S : SolutionFamily (I := I) (M := M)} {p : M}
    {R η ε : ℝ} (w : NormalizedWindow S J p κ R η) (hr : A ≤ R) (he : η ≤ ε) :
    NormalizedWindow S J p κ A ε where
  base := w.base
  smooth := w.smooth.restrict (Set.Icc_subset_Icc (neg_le_neg hr) hr)
  complete s hs := w.complete s (hs.trans hr)
  kahler s hs := w.kahler s (hs.trans hr)
  bk s hs := w.bk s (hs.trans hr)
  nc s hs := w.nc s (hs.trans hr)
  equation s hs := w.equation s (hs.trans hr)
  scalar s hs x := by
    obtain ⟨l,r⟩ := w.scalar s (hs.trans hr) x
    exact ⟨l,r.trans (add_le_add_right he 1)⟩
  curvature s hs x := (w.curvature s (hs.trans hr) x).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right he 1) (by positivity))

variable {F : AncientFlow I M}

def Blowups.refineWindow (B : Blowups F J κ 1) {τ : ℕ → ℕ} (ht : StrictMono τ)
    {N : ℕ} (hN : A ≤ (N : ℝ)) : Blowups F J κ A where
  time i := B.time (τ (i + N))
  center i := B.center (τ (i + N))
  neg i := B.neg _
  pos i := B.pos _
  depth i := by
    have hi : (i : ℝ) + N ≤ τ (i + N) := by exact_mod_cast ht.id_le (i+N)
    exact lt_of_le_of_lt (by linarith) (B.depth (τ (i + N)))
  window i := by
    have hi : (i : ℝ) + N ≤ τ (i + N) := by exact_mod_cast ht.id_le (i+N)
    apply (B.window (τ (i + N))).restrict (by linarith)
    unfold tolerance
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) N])

end

variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

/-- The sequence B is fixed before both the interval and the incoming
subsequence. In the original indexing the convergent terms are precisely
τ (σ i + N). -/
theorem AncientFlow.KappaSolution.common_sequence
    (h : F.KappaSolution J κ) (fail : ¬ F.IsTypeI) :
    ∃ B : Blowups F J κ 1, Tendsto B.time atTop atBot ∧
    ∀ A : ℝ, ∀ ha : 0 < A, ∀ τ : ℕ → ℕ, StrictMono τ →
    ∃ N : ℕ, ∃ C : Blowups F J κ A,
      (∀ i, C.time i = B.time (τ (i + N)) ∧ C.center i = B.center (τ (i + N)) ∧
        C.term i = B.term (τ (i + N))) ∧
      ∃ L : PointedFlowData.{u} (I := 𝓡 n) (C.pointed ha).D, ∃ σ : ℕ → ℕ,
        StrictMono σ ∧ StrictMono (fun i => τ (σ i + N)) ∧
        Nonempty (SmoothCGHConverges (C.pointed ha) L σ) ∧
        (∀ s ∈ Set.Ioo (-A) A, MetricComplete (L.atTime s)) ∧
        Blowups.scalar L 0 L.basepoint = 1 ∧
        ∀ s ∈ Set.Ioo (-A) A, ∀ x : L.M, 0 ≤ Blowups.scalar L s x ∧ Blowups.scalar L s x ≤ 1 := by
  obtain ⟨B⟩ := h.blowups fail zero_lt_one
  refine ⟨B,B.escape h.bounded,?_⟩
  intro A ha τ ht
  obtain ⟨N,hN⟩ := exists_nat_gt A
  let C := B.refineWindow ht hN.le
  obtain ⟨L,σ,hσ,rest⟩ := C.compactness ha
  refine ⟨N,C,fun i => ⟨rfl,rfl,rfl⟩,L,σ,hσ,?_,rest⟩
  exact fun _ _ hij => ht (Nat.add_lt_add_right (hσ hij) N)

end AncientKRF
end

import KRFScaleLower.Estimate
import KRFBackward

/-! # A nonflat limit for every prescribed scale sequence, with moving marks -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.SolutionBasic

namespace AncientKRF
open Backward
open scoped Eternal
set_option maxHeartbeats 1050000
universe u
variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ a : ℝ}

omit [ConnectedSpace M] in
theorem AncientFlow.KappaSolution.high_marks (h : F.KappaSolution J κ) (ha : a ≤ 0)
    {x : M} (hx : metricRm04At (F.S.metric a) x ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T ≥ max 1 (-a), ∃ p, δ ≤ T * F.S.scalar (-T) p := by
  obtain ⟨c,hc,hc'⟩ := h.scalar_lower ha hx
  refine ⟨c/2,by positivity,fun T hT => ?_⟩
  obtain ⟨h1,h2⟩ := max_le_iff.mp hT
  have pos : 0 < T := zero_lt_one.trans_le h1
  obtain ⟨p,hp⟩ := hc' (-T) (by linarith)
  rw [abs_neg,abs_of_pos pos] at hp
  refine ⟨p,le_trans ?_ (mul_le_mul_of_nonneg_left hp.le pos.le)⟩
  rw [← mul_div_assoc,div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

variable [T2Space (TangentBundle (𝓡 n) M)]

/-- The marks are selected on the given solution. A statement with one
prescribed fixed mark would require an additional argument. -/
theorem AncientFlow.KappaSolution.nonflat_blowdown (h : F.KappaSolution J κ)
    (ha : a ≤ 0) {x : M} (hx : metricRm04At (F.S.metric a) x ≠ 0)
    {T : ℕ → ℝ} (hp : ∀ i, 0 < T i) (ht : Tendsto T atTop atTop) :
    ∃ p : ℕ → M, ∃ c : Seed (train h hp ht p), CompleteLimit c ∧
      0 < (limit c).scalar (-1) (space c).basepoint ∧
      metricRm04At ((limit c).metric (-1)) (space c).basepoint ≠ 0 := by
  obtain ⟨δ,hδ,hm⟩ := h.high_marks ha hx
  have mark (i : ℕ) : ∃ y : M, max 1 (-a) ≤ T i → δ ≤ T i * F.S.scalar (-T i) y := by
    by_cases hbig : max 1 (-a) ≤ T i
    · obtain ⟨y,hy⟩ := hm (T i) hbig
      exact ⟨y,fun _ => hy⟩
    · exact ⟨x,fun e => (hbig e).elim⟩
  choose p hv using mark
  obtain ⟨c,u⟩ := blowdown h hp ht p
  have b : δ ≤ (limit c).scalar (-1) (space c).basepoint := by
    apply ge_of_tendsto u.scalar
    filter_upwards [u.scales.eventually (eventually_ge_atTop (max 1 (-a)))] with i hi
    exact hv (index c i) hi
  exact ⟨p,c,u,hδ.trans_le b, fun z =>
    (hδ.trans_le b).ne' (metricScalarAt_eq_zero_of_metricRm04At_eq_zero _ _ z)⟩

end AncientKRF

import KRFRank.Moving
import KRFRank.Degeneration
import KRFSphere.Dimension

/-! # Uniform lower Ricci bound on a compact ancient κ-solution -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set

open DifferentialGeometry.Geometry.Metric.Convergence


/-- Compactness precludes degeneration even along moving centers.
The constant and time threshold are independent of the center. -/
theorem uniform_scaled_lower [CompactSpace M] (h : F.KappaSolution J κ) :
    ∃ a > (0:ℝ), ∀ᶠ T in atTop, ∀ x, ScaledLower F x T a := by
  by_cases hn : n = 0
  · let : Subsingleton (EuclideanSpace ℝ (Fin n)) :=
      Module.finrank_zero_iff.mp (by simpa using hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 0)
    refine ⟨1,zero_lt_one,Eventually.of_forall fun T x v => ?_⟩
    have hv : v = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin n)) _ _
    rw [hv]
    simp
  obtain ⟨q⟩ := (inferInstance : Nonempty M)
  have hd : 2 ≤ n := by
    obtain ⟨a,ha⟩ := Sphere.kahler_even (h.kahler 0 le_rfl) q
    omega
  let : NeZero n := ⟨hn⟩
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : T2Space (TangentBundle (𝓡 n) M) := inferInstance
  by_contra! hb
  have bad (i : ℕ) : ∃ T ≥ (i:ℝ)+1, ∃ x, ¬ ScaledLower F x T (tolerance i) :=
    frequently_atTop.mp (hb _ (tolerance_pos i)) _
  choose T hT p hp using bad
  have ht (i) : 0 < T i := lt_of_lt_of_le (by positivity) (hT i)
  have hu : Tendsto T atTop atTop := tendsto_atTop_mono
    (fun i => (le_add_of_nonneg_right zero_le_one).trans (hT i)) tendsto_natCast_atTop_atTop
  obtain ⟨c⟩ := seed_exists (train h ht hu p)
  let : CompactSpace (space c).M := compact_moving_limit c hd
  let : ConnectedSpace (space c).M := c.targetConn
  obtain ⟨G,_,he,hG⟩ := marked_ancient c
  let x := (space c).basepoint
  have hx := hG.compact_ricci_positive 0 le_rfl x
  rw [he,← initial c] at hx
  obtain ⟨a,ha,hl⟩ := positive_near c x hx
  obtain ⟨i,hi,hi'⟩ := (hl.and ((tolerance_zero.comp
    (increasing c).tendsto_atTop).eventually (gt_mem_nhds ha))).exists
  rw [show compare c i x = p (index c i) from centered c i] at hi
  have hh : ScaledLower F (p (index c i)) (T (index c i)) a :=
    (scaled_iff (ht (index c i))).mpr hi
  apply hp (index c i)
  intro v
  refine le_trans (mul_le_mul_of_nonneg_right (le_of_lt hi') ?_) (hh v)
  by_cases hz : v = 0
  · simp [hz]
  exact ((F.S.metric _).pos _ v hz).le

/-- A pointwise subsequence test is equivalent to a uniform lower bound in
space holding for the entire sufficiently remote past. -/
theorem compact_iff_scaled (h : F.KappaSolution J κ) (p : M) :
    (CompactSpace M ↔ ∃ a > (0:ℝ), ∃ᶠ T in atTop, ScaledLower F p T a) ∧
    (CompactSpace M ↔ ∃ a > (0:ℝ), ∀ᶠ T in atTop, ∀ x, ScaledLower F x T a) := by
  have hf : (∃ a > (0:ℝ), ∀ᶠ T in atTop, ∀ x, ScaledLower F x T a) →
      ∃ a > (0:ℝ), ∃ᶠ T in atTop, ScaledLower F p T a := by
    rintro ⟨a,ha,hl⟩
    exact ⟨a,ha,(hl.mono fun _ hl' => hl' p).frequently⟩
  have hs : (∃ a > (0:ℝ), ∃ᶠ T in atTop, ScaledLower F p T a) → CompactSpace M := by
    rintro ⟨a,ha,hl⟩
    exact compact_of_frequent_lower h p ha hl
  exact ⟨⟨fun _ => hf (uniform_scaled_lower h),hs⟩,⟨fun _ => uniform_scaled_lower h,hs ∘ hf⟩⟩

end Backward
end AncientKRF
end

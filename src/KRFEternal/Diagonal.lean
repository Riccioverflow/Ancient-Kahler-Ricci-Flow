import KRFEternal.Stage

/-!
# One diagonal for all comparison maps

The j-th row is a normalized solution on (−j−1,j+1). Indexing the
diagonal starting at j gives a genuine subsequence of row j.
-/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits

set_option maxHeartbeats 1600000
universe u
namespace AncientKRF
namespace Eternal
variable {n : ℕ} [NeZero n]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  (B : Blowups F J κ 1)

variable {B} (c : Seed B)

def radius (j : ℕ) : ℝ := (j : ℝ) + 1

theorem positive (j : ℕ) : 0 < radius j := by unfold radius; positivity

theorem covers (t : ℝ) : ∃ j, t ∈ Set.Ioo (-radius j) (radius j) := by
  obtain ⟨j,hj⟩ := exists_nat_gt |t|
  exact ⟨j, abs_lt.mp (hj.trans (lt_add_one _))⟩

def row : (j : ℕ) → Stage c (positive j)
  | 0 => (extract c (positive 0) strictMono_id).choose
  | j+1 => (extract c (positive (j+1)) (row j).mono).choose

theorem step (j : ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (row c (j+1)).σ = (row c j).σ ∘ f := by
  rw [row]
  exact (extract c (positive (j+1)) (row c j).mono).choose_spec

def diag (i : ℕ) : ℕ := (row c i).σ i

theorem diag_mono : StrictMono (diag c) := by
  apply strictMono_nat_of_lt_succ
  intro j
  obtain ⟨f,hf,he⟩ := step c j
  unfold diag
  rw [he]
  exact (row c j).mono (Nat.lt_of_succ_le (hf.id_le (j+1)))

theorem nested {j k : ℕ} (h : j ≤ k) (i : ℕ) :
    ∃ l, (row c k).σ i = (row c j).σ l := by
  induction k, h using Nat.le_induction generalizing i with
  | base => exact ⟨i,rfl⟩
  | succ k _ ih =>
    obtain ⟨f,_,he⟩ := step c k
    rw [he]
    exact ih (f i)

theorem factor (j : ℕ) : ∃ f : ℕ → ℕ, StrictMono f ∧
    ∀ i, diag c (i + j) = (row c j).σ (f i) := by
  choose f hf using fun i => nested c (Nat.le_add_left j i) (i+j)
  refine ⟨f,?_,hf⟩
  intro i k hik
  apply (row c j).mono.lt_iff_lt.mp
  rw [← hf i, ← hf k]
  exact diag_mono c (Nat.add_lt_add_right hik j)

theorem diag_converges (j : ℕ) (t : ℝ) (ht : t ∈ Set.Ioo (-radius j) (radius j))
    (x : (space c).M) (v w : TangentSpace (𝓡 n) x) :
    Tendsto (fun i => pull c (diag c i) t x v w) atTop
      (𝓝 (((row c j).g t).inner x v w)) := by
  obtain ⟨f,hf,he⟩ := factor c j
  apply (tendsto_add_atTop_iff_nat j).mp
  refine Tendsto.congr' (Eventually.of_forall fun i => ?_)
    (((row c j).conv t ht x v w).comp hf.tendsto_atTop)
  change pull c ((row c j).σ (f i)) t x v w = pull c (diag c (i+j)) t x v w
  rw [he]

/-- Equality on overlaps uses the Hausdorff property of the real numbers.
Both limits use exactly the same pullback of the same original metric. -/
theorem agree {j k : ℕ} {t : ℝ}
    (hj : t ∈ Set.Ioo (-radius j) (radius j)) (hk : t ∈ Set.Ioo (-radius k) (radius k)) :
    (row c j).g t = (row c k).g t := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  exact tendsto_nhds_unique (diag_converges c j t hj x v w) (diag_converges c k t hk x v w)

def metric (t : ℝ) : SmoothRiemannianMetric (𝓡 n) (space c).M :=
  (row c (covers t).choose).g t

theorem metric_eq (j : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-radius j) (radius j)) :
    metric c t = (row c j).g t :=
  agree c (covers t).choose_spec ht

end Eternal
end AncientKRF

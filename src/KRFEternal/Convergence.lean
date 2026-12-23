import KRFEternal.Global
import KRFEternal.Subsequence

/-!
# Smooth convergence to the eternal solution

Every fixed compact set eventually lies in the chart domains. The error
is measured on those very domains, with a fixed reference metric.
For the library's smooth convergence predicate we also identify the
individual time, center, metric family, and comparison map of every term.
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

def index : ℕ → ℕ := c.compactness.subseq ∘ diag c

theorem increasing : StrictMono (index c) := c.compactness.strictMono.comp (diag_mono c)

def compare (i : ℕ) : (space c).M → M := (maps c).map (diag c i)

theorem centered (i : ℕ) : compare c i (space c).basepoint = B.center (index c i) :=
  (maps c).basepoint_map (diag c i)

def onWindow (j : ℕ) : PointedFlowData.{u} (I := 𝓡 n) (interval (positive j)) :=
  flowOfMetric _ (space c) (metric c) (solves_window c j)

/-- Starting at term j of the diagonal already suffices for the window
of radius j+1. The additional index function only describes where those
exact terms appear in a flow sequence with the required time domain. -/
def SmoothTail (j : ℕ) : Prop :=
  ∃ (C : Blowups F J κ (radius j)) (φ : ℕ → ℕ), StrictMono φ ∧
    ∃ H : SmoothCGHConverges (C.pointed (positive j)) (onWindow c j) φ,
      ∀ i, C.time (φ i) = B.time (index c (i+j)) ∧
           C.center (φ i) = B.center (index c (i+j)) ∧
           C.term (φ i) = B.term (index c (i+j)) ∧
           H.spatial.maps.map i = compare c (i+j)

theorem smooth_tail (j : ℕ) : SmoothTail c j := by
  obtain ⟨C,φ,hφ,hmatch,hsm⟩ := (row c j).smooth
  obtain ⟨H,hmap⟩ := hsm (metric c) (fun _ ht => metric_eq c j ht) (solves_window c j)
  obtain ⟨f,hf,he⟩ := factor c j
  refine ⟨C,φ ∘ f,hφ.comp hf,along H hf,?_⟩
  intro i
  unfold index compare
  simp only [Function.comp_apply, he]
  refine ⟨(hmatch (f i)).1,(hmatch (f i)).2.1,(hmatch (f i)).2.2,?_⟩
  have h : ∀ a b : ℕ, a = b → ((maps c).map a : (space c).M → M) = ((maps c).map b : (space c).M → M) := by
    rintro a b rfl
    rfl
  exact (hmap (f i)).trans (h _ _ (he i).symm)

/-- Uniform convergence in every spatial derivative order on compact
space-time cylinders, expressed directly in terms of the common maps. -/
def SmoothOnCompacts : Prop :=
  ∀ K : Set (space c).M, IsCompact K → ∀ p : ℕ, ∀ a b : ℝ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in atTop, K ⊆ (maps c).source (diag c i) ∧
      ∀ t ∈ Set.Icc a b, Fields.Open.chartError (maps c) (diag c i) (metric c) K p t < ε

theorem smooth_on_compacts : SmoothOnCompacts c := by
  intro K hK p a b ε hε
  obtain ⟨j,hj⟩ := exists_nat_gt (max (-a) b)
  have hr : max (-a) b < radius j := hj.trans (lt_add_one _)
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hr
  have hsub : Set.Icc a b ⊆ Set.Ioo (-radius j) (radius j) :=
    fun t ht => ⟨lt_of_lt_of_le (neg_lt.mp h1) ht.1, lt_of_le_of_lt ht.2 h2⟩
  obtain ⟨N,hN⟩ := (row c j).uniform (metric c) (fun _ ht => metric_eq c j ht)
    K hK p a b hsub ε hε
  obtain ⟨U,hU⟩ := (maps c).source_subset hK
  obtain ⟨f,hf,he⟩ := factor c j
  filter_upwards [eventually_ge_atTop (N+j), eventually_ge_atTop U] with i hi hu
  refine ⟨hU _ (hu.trans ((diag_mono c).id_le i)),?_⟩
  have hdi : diag c i = (row c j).σ (f (i-j)) := by
    rw [← he, Nat.sub_add_cancel (by omega : j ≤ i)]
  rw [hdi]
  exact hN _ ((show N ≤ i-j by omega).trans (hf.id_le _))

end Eternal
end AncientKRF

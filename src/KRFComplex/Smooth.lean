import KRFComplex.Coefficients
import KRFComplex.Jets

/-! # Smooth local convergence of parallel complex structures

On a chart compactum, a hypothetical failure of a jet estimate would give
an ordinary sequence of failures. Choose that sequence to converge uniformly
in order zero and to solve the parallel equation on a common neighborhood.
The first-order equation then rules out the failure at every finite order.
-/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Convergence
namespace AncientKRF.Parallel
set_option maxHeartbeats 1100000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {l : Filter ℕ} [l.NeBot] {G : ℕ → SmoothRiemannianMetric I M}
  {g R : SmoothRiemannianMetric I M} {J : TangentJ I M} {K : ℕ → TangentJ I M}
open DifferentialGeometry.Analysis.Calculus.MapConvergence

omit [l.NeBot] in
private theorem probe {V W : Type*} [PseudoMetricSpace W]
    {f : ℕ → V → W} {g : V → W} {S : Set V} {Q P : ℕ → Prop}
    (hl : l ≤ atTop) (hu : TendstoUniformlyOn f g l S)
    (hq : ∀ᶠ i in l, Q i) (hp : ∃ᶠ i in l, P i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ i, Q (φ i)) ∧ (∀ i, P (φ i)) ∧
      TendstoUniformlyOn (fun i => f (φ i)) g atTop S := by
  let d := fun m : ℕ => 1/((m:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h (m : ℕ) : ∃ᶠ i in atTop, ((∀ y ∈ S, dist (g y) (f i y) < d m) ∧ Q i) ∧ P i := by
    have hh := Metric.tendstoUniformlyOn_iff.mp hu (d m) (by dsimp [d]; positivity)
    exact ((hh.and hq).and_frequently hp).filter_mono hl
  obtain ⟨φ,hφ,hsel⟩ := extraction_forall_of_frequently h
  refine ⟨φ,hφ,fun i => (hsel i).1.2,fun i => (hsel i).2,?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hd.eventually (gt_mem_nhds hε)] with i hi y hy
  exact ((hsel i).1.1 y hy).trans hi

/-- A bound on all derivatives up to any prescribed order along the input filter. -/
theorem matrix_jets (hl : l ≤ atTop)
    (hc : MetricCInfConvergenceOnCompacts G g R)
    (hk : ∀ x w, Tendsto (fun i => K i x w) l (𝓝 (J x w)))
    (hp : ∀ C : Set M, IsCompact C → ∀ᶠ i in l, ∀ x ∈ C, ParallelAt (G i) (K i) x)
    (a : M) (S : Set E) (hS : IsCompact S) (hs : S ⊆ region I a)
    (p : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ r ≤ p, ∀ x ∈ S,
      mapDerivNorm r (matrix (K i) a) (matrix J a) x ≤ ε := by
  let _ := FiniteDimensional.proper ℝ E
  have ho : IsOpen (region I a) := isOpen_interior
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp
    (matrix_c1 hl hc hk hp a).1 S hs hS
  obtain ⟨C,hC,hSC,hCs⟩ := exists_compact_between hS ho hs
  let U := interior C
  have hU : IsOpen U := isOpen_interior
  have hUs : U ⊆ region I a := interior_subset.trans hCs
  have hC' := hC.image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := I) a).mono (hCs.trans interior_subset))
  by_contra hbad
  obtain ⟨φ,hφ,hgood,hfail,h0⟩ := probe hl hu (hp _ hC') (not_eventually.mp hbad)
  have hpar (i : ℕ) (y : E) (hy : y ∈ U) :
      ParallelAt (G (φ i)) (K (φ i)) ((extChartAt I a).symm y) :=
    hgood i _ (mem_image_of_mem _ (interior_subset hy))
  have hF (i : ℕ) : ContDiffOn ℝ ∞ (matrix (K (φ i)) a) U := by
    intro y hy
    have hh := (hpar i y hy).matrix_smooth (inverse_good (hUs hy))
    rw [(extChartAt I a).right_inv (interior_subset (hUs hy))] at hh
    exact hh.contDiffWithinAt
  obtain ⟨hsmooth,he⟩ := smooth_matrix_limit hl hc hk hp a
  have hA := (action_gamma_converges hc a).comp_subseq hφ
  have hj := LocalEquation.jets (f := fun i => matrix (K (φ i)) a) (g := matrix J a)
    (A := fun i y => action (gamma (G (φ i)) a y)) (B := fun y => action (gamma g a y))
    hU hS hSC (fun i => (action_smooth (gamma_smooth _ _)).mono hUs)
    ((action_smooth (gamma_smooth _ _)).mono hUs)
    (fun D hD hDU => hA D hD (hDU.trans hUs)) hF (hsmooth.mono hUs)
    (fun i y hy => equation_on_chart (hUs hy) (hpar i y hy))
    (fun y hy => he y (hUs hy)) h0
  obtain ⟨N,hN⟩ := hj p ε hε
  exact hfail N (hN N le_rfl)

end AncientKRF.Parallel
end

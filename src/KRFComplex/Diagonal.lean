import KRFComplex.Smooth

/-! # A single subsequence for a countable covering family of charts -/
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

/-- Convergence of the matrices in a covering family of coordinates.
The charts and their domains are fixed before further extractions. -/
def SmoothCharts (K : ℕ → TangentJ I M) (J : TangentJ I M) : Prop :=
  ∃ (a : ℕ → M) (U : ℕ → Set E),
    (∀ m, IsOpen (U m) ∧ U m ⊆ region I (a m) ∧
      (∀ᶠ i in atTop, ContDiffOn ℝ ∞ (matrix (K i) (a m)) (U m)) ∧
      ContDiffOn ℝ ∞ (matrix J (a m)) (U m) ∧
      MapCInfConvergenceOnCompacts (U m) (fun i => matrix (K i) (a m)) (matrix J (a m))) ∧
    ∀ x : M, ∃ m, x ∈ (extChartAt I (a m)).source ∧ extChartAt I (a m) x ∈ U m

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem SmoothCharts.comp_subseq (h : SmoothCharts K J)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : SmoothCharts (K ∘ φ) J := by
  obtain ⟨a,U,hs,hu⟩ := h
  refine ⟨a,U,fun m => ?_,hu⟩
  obtain ⟨ho,hU,hf,hg,hc⟩ := hs m
  exact ⟨ho,hU,hφ.tendsto_atTop.eventually hf,hg,hc.comp_subseq hφ⟩

omit [T2Space M] [IsManifold I ∞ M] in
private theorem coordinate_cover [Nonempty M] :
    ∃ (a : ℕ → M) (S : ℕ → Set E), (∀ m, IsCompact (S m) ∧ S m ⊆ region I (a m)) ∧
      ∀ x : M, ∃ m, x ∈ (extChartAt I (a m)).source ∧ extChartAt I (a m) x ∈ interior (S m) := by
  let _ := FiniteDimensional.proper ℝ E
  have h (x : M) : ∃ C : Set E, IsCompact C ∧ extChartAt I x x ∈ interior C ∧ C ⊆ region I x :=
    exists_compact_subset isOpen_interior (by
      change extChartAt I x x ∈ interior (extChartAt I x).target
      rw [(isOpen_extChartAt_target (I := I) x).interior_eq]
      exact mem_extChartAt_target x)
  choose C hc hx hs using h
  let U := fun x : M => (extChartAt I x).source ∩ (extChartAt I x) ⁻¹' interior (C x)
  have hn (x : M) : U x ∈ 𝓝 x :=
    inter_mem ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
      ((continuousAt_extChartAt x).preimage_mem_nhds (isOpen_interior.mem_nhds (hx x)))
  obtain ⟨D,hD,hcov⟩ := countable_cover_nhds_of_sigmaCompact hn
  have hmem (y : M) : ∃ x ∈ D, y ∈ U x := by
    have hy : y ∈ ⋃ x ∈ D, U x := by rw [hcov]; exact mem_univ _
    obtain ⟨i,hi,hy'⟩ := mem_iUnion₂.mp hy
    exact ⟨i,hi,hy'⟩
  obtain ⟨x,hxD,_⟩ := hmem (Classical.arbitrary M)
  obtain ⟨a,ha⟩ := hD.exists_eq_range ⟨x,hxD⟩
  refine ⟨a,fun m => C (a m),fun m => ⟨hc _,hs _⟩,fun y => ?_⟩
  obtain ⟨z,hz,hy⟩ := hmem y
  rw [ha] at hz
  obtain ⟨m,rfl⟩ := hz
  exact ⟨m,hy⟩

theorem smooth_subsequence [Nonempty M] (hl : l ≤ atTop)
    (hc : MetricCInfConvergenceOnCompacts G g R)
    (hk : ∀ x w, Tendsto (fun i => K i x w) l (𝓝 (J x w)))
    (hp : ∀ C : Set M, IsCompact C → ∀ᶠ i in atTop, ∀ x ∈ C, ParallelAt (G i) (K i) x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ SmoothCharts (K ∘ φ) J := by
  obtain ⟨a,S,hS,hcov⟩ := coordinate_cover (I := I) (M := M)
  let d := fun p : ℕ => 1/((p:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpl C hC := (hp C hC).filter_mono hl
  have h (p : ℕ) : ∃ᶠ i in atTop, ∀ m ∈ Finset.range (p+1), ∀ r ≤ p, ∀ x ∈ S m,
      mapDerivNorm r (matrix (K i) (a m)) (matrix J (a m)) x ≤ d p := by
    refine Frequently.filter_mono ?_ hl
    apply Eventually.frequently
    apply (eventually_all_finset _).mpr
    intro m _
    exact matrix_jets hl hc hk hpl _ _ (hS m).1 (hS m).2 p (d p) (by dsimp [d]; positivity)
  obtain ⟨φ,hφ,hsel⟩ := extraction_forall_of_frequently h
  refine ⟨φ,hφ,a,fun m => interior (S m),fun m => ?_,hcov⟩
  obtain ⟨hC,hCs⟩ := hS m
  have hC' := hC.image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := I) (a m)).mono (hCs.trans interior_subset))
  have hU := interior_subset.trans hCs
  refine ⟨isOpen_interior,hU,?_,((smooth_matrix_limit hl hc hk hpl (a m)).1.mono hU),?_⟩
  · filter_upwards [hφ.tendsto_atTop.eventually (hp _ hC')] with i hi y hy
    have hp' := hi _ (mem_image_of_mem _ (interior_subset hy))
    have he := hp'.matrix_smooth (inverse_good (hU hy))
    rw [(extChartAt I (a m)).right_inv (interior_subset (hU hy))] at he
    exact he.contDiffWithinAt
  · intro T _ ht p ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hd.eventually (gt_mem_nhds hε))
    refine ⟨max m (max p N),fun i hi r hr x hx => ?_⟩
    obtain ⟨hm,hp',hn⟩ := (show m ≤ i ∧ p ≤ i ∧ N ≤ i by simpa only [max_le_iff] using hi)
    exact (hsel i m (Finset.mem_range.mpr (by omega)) r (hr.trans hp') x
      (interior_subset (ht hx))).trans (hN i hn).le

end AncientKRF.Parallel
end

import KRFParallel.Equation

/-!
# A smooth limit of parallel endomorphisms

All metrics are on one manifold, and the parallel equation is required
only on each fixed compact set eventually. There is no a priori smoothness,
equicontinuity or boundedness hypothesis on the limiting endomorphism.
-/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Convergence
namespace AncientKRF.Parallel
set_option maxHeartbeats 1000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {l : Filter ℕ} [l.NeBot] {G : ℕ → SmoothRiemannianMetric I M}
  {g R : SmoothRiemannianMetric I M} {J : TangentJ I M} {K : ℕ → TangentJ I M}

theorem smooth_matrix_limit (hl : l ≤ atTop)
    (hc : MetricCInfConvergenceOnCompacts G g R)
    (hk : ∀ x w, Tendsto (fun i => K i x w) l (𝓝 (J x w)))
    (hp : ∀ C : Set M, IsCompact C → ∀ᶠ i in l, ∀ x ∈ C, ParallelAt (G i) (K i) x)
    (a : M) :
    ContDiffOn ℝ ∞ (matrix J a) (region I a) ∧
      ∀ y ∈ region I a, HasFDerivAt (matrix J a) (action (gamma g a y) (matrix J a y)) y := by
  refine parallel_limit (l := l) (Γ := fun i => gamma (G i) a) (F := fun i => matrix (K i) a)
    isOpen_interior (gamma_smooth g a) (fun _ hy => gamma_limit hl hc a hy)
    (fun y _ w => matrix_limit hk a y w) ?_
  intro y hy
  let _ := FiniteDimensional.proper ℝ E
  obtain ⟨C,hC,hyC,hCt⟩ := exists_compact_subset isOpen_interior hy
  have hC' := hC.image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := I) a).mono (hCt.trans interior_subset))
  filter_upwards [tendsto_fst.eventually (hp _ hC'),
    tendsto_snd.eventually (mem_interior_iff_mem_nhds.mp hyC)] with p hi hz
  exact equation_on_chart (hCt hz) (hi _ (mem_image_of_mem _ hz))

theorem stable (hl : l ≤ atTop)
    (hc : MetricCInfConvergenceOnCompacts G g R)
    (hk : ∀ x w, Tendsto (fun i => K i x w) l (𝓝 (J x w)))
    (hp : ∀ C : Set M, IsCompact C → ∀ᶠ i in l, ∀ x ∈ C, ParallelAt (G i) (K i) x)
    (x : M) : ParallelAt g J x := by
  obtain ⟨hs,hd⟩ := smooth_matrix_limit hl hc hk hp x
  have hx := self_mem_chartLeviCivitaGoodSet (I := I) x
  have hy := chartLeviCivitaGoodSet_extChartAt_mem_interior hx
  exact parallel_of_equation hx ((hs _ hy).contDiffAt (isOpen_interior.mem_nhds hy)) (hd _ hy)

end AncientKRF.Parallel

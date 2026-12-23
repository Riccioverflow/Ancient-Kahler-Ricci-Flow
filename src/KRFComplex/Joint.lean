import KRFParallel.Stability

/-! # Joint convergence of parallel endomorphisms and their first derivatives -/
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

section
variable {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : Type*} {q : Filter ι}

private theorem joint_first [FiniteDimensional ℝ U] {f : ι → U → W} {g : U → W}
    {A : ι → U → W →L[ℝ] U →L[ℝ] W} {B : U → W →L[ℝ] U →L[ℝ] W}
    {x : U} (h : Tendsto (fun i => f i x) q (𝓝 (g x)))
    (ha : Tendsto (fun p : ι × U => A p.1 p.2) (q ×ˢ 𝓝 x) (𝓝 (B x)))
    (hd : ∀ᶠ p in q ×ˢ 𝓝 x, HasFDerivAt (f p.1) (A p.1 p.2 (f p.1 p.2)) p.2)
    (hg : HasFDerivAt g (B x (g x)) x) :
    Tendsto (fun p : ι × U => f p.1 p.2) (q ×ˢ 𝓝 x) (𝓝 (g x)) ∧
    Tendsto (fun p : ι × U => fderiv ℝ (f p.1) p.2) (q ×ˢ 𝓝 x) (𝓝 (fderiv ℝ g x)) := by
  obtain ⟨C,hC⟩ := LocalEquation.bound_of_equation (f := f) (A := A) (g := g) (B := B) h ha hd
  let D := fun i y => A i y (f i y)
  have hb : ∀ᶠ p in q ×ˢ 𝓝 x, HasFDerivAt (f p.1) (D p.1 p.2) p.2 ∧
      ‖D p.1 p.2‖ ≤ (‖B x‖+1)*C := by
    filter_upwards [hd,hC,ha.norm.eventually (gt_mem_nhds (lt_add_one ‖B x‖))] with p h1 h2 h3
    exact ⟨h1,((A p.1 p.2).le_opNorm _).trans
      (mul_le_mul (le_of_lt h3) h2 (norm_nonneg _) (by positivity))⟩
  have hf := LocalEquation.joint (g := g) (D := D) h hb
  have he : Continuous (fun z : (W →L[ℝ] U →L[ℝ] W) × W => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  refine ⟨hf,?_⟩
  rw [hg.fderiv]
  apply ((he.tendsto _).comp (ha.prodMk_nhds hf)).congr'
  filter_upwards [hd] with p hp
  exact hp.fderiv.symm

omit [NormedSpace ℝ U] [NormedSpace ℝ W] in
private theorem local_of_joint {s : Set U} (hs : IsOpen s)
    {f : ι → U → W} {g : U → W} (hg : ContinuousOn g s)
    (h : ∀ x ∈ s, Tendsto (fun p : ι × U => f p.1 p.2) (q ×ˢ 𝓝 x) (𝓝 (g x))) :
    TendstoLocallyUniformlyOn f g q s := by
  apply hs.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro x hx
  have hc := (hg.continuousAt (hs.mem_nhds hx)).tendsto
  exact ((hc.comp tendsto_snd).prodMk_nhds (h x hx)).mono_right
    (Inseparable.refl (g x)).nhds_le_uniformity

end

theorem matrix_c1 (hl : l ≤ atTop)
    (hc : MetricCInfConvergenceOnCompacts G g R)
    (hk : ∀ x w, Tendsto (fun i => K i x w) l (𝓝 (J x w)))
    (hp : ∀ C : Set M, IsCompact C → ∀ᶠ i in l, ∀ x ∈ C, ParallelAt (G i) (K i) x)
    (a : M) :
    TendstoLocallyUniformlyOn (fun i => matrix (K i) a) (matrix J a) l (region I a) ∧
    TendstoLocallyUniformlyOn (fun i => fderiv ℝ (matrix (K i) a))
      (fderiv ℝ (matrix J a)) l (region I a) := by
  obtain ⟨hs,he⟩ := smooth_matrix_limit hl hc hk hp a
  have hj (y : E) (hy : y ∈ region I a) :
      Tendsto (fun p : ℕ × E => matrix (K p.1) a p.2) (l ×ˢ 𝓝 y) (𝓝 (matrix J a y)) ∧
      Tendsto (fun p : ℕ × E => fderiv ℝ (matrix (K p.1) a) p.2) (l ×ˢ 𝓝 y)
        (𝓝 (fderiv ℝ (matrix J a) y)) := by
    apply joint_first (A := fun i z => action (gamma (G i) a z))
      (B := fun z => action (gamma g a z))
      (tendsto_operator (matrix_limit hk a y)) (action_limit (gamma_limit hl hc a hy)) _ (he y hy)
    let _ := FiniteDimensional.proper ℝ E
    obtain ⟨C,hC,hyC,hCt⟩ := exists_compact_subset isOpen_interior hy
    have hC' := hC.image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) a).mono (hCt.trans interior_subset))
    filter_upwards [tendsto_fst.eventually (hp _ hC'),
      tendsto_snd.eventually (mem_interior_iff_mem_nhds.mp hyC)] with p hi hz
    exact equation_on_chart (hCt hz) (hi _ (mem_image_of_mem _ hz))
  refine ⟨local_of_joint isOpen_interior hs.continuousOn (fun y hy => (hj y hy).1),
    local_of_joint isOpen_interior ?_ (fun y hy => (hj y hy).2)⟩
  intro y hy
  exact ((hs.contDiffAt (isOpen_interior.mem_nhds hy)).continuousAt_fderiv (by simp)).continuousWithinAt

end AncientKRF.Parallel
end

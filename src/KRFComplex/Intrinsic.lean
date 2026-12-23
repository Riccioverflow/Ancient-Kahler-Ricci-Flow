import KRFComplex.Diagonal
import DifferentialGeometry.Geometry.Connection.Hessian.ChartEstimate
import DifferentialGeometry.Geometry.Metric.Coordinates.ChartVelocityBound

/-! # Uniform intrinsic control of the varying complex structures -/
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
open DifferentialGeometry.Geometry.Metric.Coordinates

omit [T2Space M] [SigmaCompactSpace M] in
theorem close_in_chart (g : SmoothRiemannianMetric I M)
    (a : M) {S : Set M} (hS : IsCompact S) (hs : S ⊆ (extChartAt I a).source)
    {U : Set E} (hU : extChartAt I a '' S ⊆ U)
    (hc : MapCInfConvergenceOnCompacts U (fun i => matrix (K i) a) (matrix J a))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ S, ∀ v : TangentSpace I x,
      Real.sqrt (g.inner x (K i x v - J x v) (K i x v - J x v)) ≤
        ε * Real.sqrt (g.inner x v v) := by
  have hg : S ⊆ chartLeviCivitaGoodSet (I := I) a := by
    rwa [chartLeviCivitaGoodSet_eq_extChartAt_source]
  obtain ⟨B,hb,hu⟩ := exists_pos_sqrt_inner_symmL_le_mul_norm_on_compact g a hS
    (fun _ hx => chartLeviCivitaGoodSet_mem_baseSet (hg hx))
  obtain ⟨C,hc',hl⟩ := exists_norm_trivToE_le_sqrt_inner g a hS
    (fun _ hx => chartLeviCivitaGoodSet_mem_chartAt_source (hg hx))
  have hA := hS.image_of_continuousOn ((continuousOn_extChartAt a).mono hs)
  let δ := ε / (B * (C+1))
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N,hN⟩ := hc _ hA hU 0 δ hd
  filter_upwards [eventually_ge_atTop N] with i hi x hx v
  let y := extChartAt I a x
  let L := matrix (K i) a y - matrix J a y
  have hL : ‖L‖ ≤ δ := by
    have h := hN i hi 0 le_rfl y (mem_image_of_mem _ hx)
    rw [mapDerivNorm,norm_iteratedFDeriv_zero] at h
    exact h
  let w := K i x v - J x v
  have hw : trivToE I a x w = L (trivToE I a x v) := by
    dsimp only [L,y,w]
    rw [sub_apply,matrix_vector _ (hg hx),matrix_vector _ (hg hx),map_sub]
  have HH : Real.sqrt (g.inner x w w) ≤ B * ‖trivToE I a x w‖ := by
    have ht := hu x hx (trivToE I a x w)
    change Real.sqrt (g.inner x (trivFromE I a x (trivToE I a x w))
      (trivFromE I a x (trivToE I a x w))) ≤ _ at ht
    rwa [from_to (hg hx)] at ht
  rw [hw] at HH
  refine HH.trans ((mul_le_mul_of_nonneg_left (L.le_opNorm _) hb.le).trans ?_)
  have hsmall : B * δ * C ≤ ε := by
    have hh : B * δ * (C+1) = ε := by
      rw [mul_comm B, mul_assoc]
      exact div_mul_cancel₀ _ (by positivity)
    linarith only [hh,mul_pos hb hd]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hL (hl x hx v) (norm_nonneg _) hd.le) hb.le).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsmall (Real.sqrt_nonneg _)

omit [T2Space M] [SigmaCompactSpace M] in
theorem SmoothCharts.intrinsic [LocallyCompactSpace H] (h : SmoothCharts K J)
    (g : SmoothRiemannianMetric I M) {S : Set M} (hS : IsCompact S)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ S, ∀ v : TangentSpace I x,
      Real.sqrt (g.inner x (K i x v - J x v) (K i x v - J x v)) ≤
        ε * Real.sqrt (g.inner x v v) := by
  obtain ⟨a,U,hs,hu⟩ := h
  let P (i : ℕ) (x : M) := ∀ v : TangentSpace I x,
      Real.sqrt (g.inner x (K i x v - J x v) (K i x v - J x v)) ≤
        ε * Real.sqrt (g.inner x v v)
  have H : ∀ᶠ z : ℕ × M in atTop ×ˢ 𝓝ˢ S, P z.1 z.2 := by
    apply hS.mem_prod_nhdsSet_of_forall
    intro x _
    obtain ⟨m,hx,hy⟩ := hu x
    have hv : (extChartAt I (a m)).source ∩ (extChartAt I (a m)) ⁻¹' U m ∈ 𝓝 x :=
      inter_mem ((isOpen_extChartAt_source _).mem_nhds hx)
        ((continuousAt_extChartAt' hx).preimage_mem_nhds ((hs m).1.mem_nhds hy))
    let _ := FiniteDimensional.proper ℝ E
    let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
    obtain ⟨W,hw,ho,hxw⟩ := mem_nhds_iff.mp hv
    obtain ⟨C,hC,hxC,hCW⟩ := exists_compact_subset ho hxw
    have hb := close_in_chart g (a m) hC (fun _ hz => (hw (hCW hz)).1)
      (image_subset_iff.mpr (fun _ hz => (hw (hCW hz)).2)) (hs m).2.2.2.2 he
    change ∀ᶠ z : ℕ × M in atTop ×ˢ 𝓝 x, P z.1 z.2
    filter_upwards [tendsto_fst.eventually hb,tendsto_snd.eventually
      (mem_interior_iff_mem_nhds.mp hxC)] with z hz hz'
    exact hz _ hz'
  exact H.curry.mono fun _ hi => hi.self_of_nhdsSet

end AncientKRF.Parallel
end

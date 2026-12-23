import KRFFlat.Ray

/-! # Short rays in a chart and uniform control along the full parameter interval. -/
noncomputable section
open Bundle Manifold Set Function Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial
namespace AncientKRF.Flat
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

variable {e : PartialDiffeomorph I 𝓘(ℝ,E) M E 1}

omit [CompleteSpace E] [IsManifold I ∞ M] [I.Boundaryless] in
theorem small_rays {p : M} (hp : p ∈ e.source) (ep : e p = 0)
    {P : M → Prop} (h : ∀ᶠ z in 𝓝 p, P z) :
    ∀ᶠ x in 𝓝 p, ∀ t ∈ Icc (0:ℝ) 1,
      t • e x ∈ e.target ∧ P (e.symm (t • e x)) := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t _
  have et : (0:E) ∈ e.target := ep ▸ e.map_source hp
  have f : ContinuousAt e p := e.contMDiffOn_toFun.continuousOn.continuousAt
    (e.open_source.mem_nhds hp)
  have i : ContinuousAt e.symm (0:E) := e.symm.contMDiffOn_toFun.continuousOn.continuousAt
    (e.open_target.mem_nhds et)
  have s : e.symm 0 = p := by rw [← ep]; exact e.left_inv hp
  have c : ContinuousAt (fun z : M × ℝ => z.2 • e z.1) (p,t) :=
    continuousAt_snd.smul (f.comp continuousAt_fst)
  refine c.eventually (p := fun a => a ∈ e.target ∧ P (e.symm a)) ?_
  change ∀ᶠ a in 𝓝 (t • e p), a ∈ e.target ∧ P (e.symm a)
  rw [ep, smul_zero]
  exact (e.open_target.eventually_mem et).and (i.eventually (p := P) (by rwa [s]))

omit [CompleteSpace E] [IsManifold I ∞ M] [I.Boundaryless] in
theorem chart_ray {t : ℝ} {u : E} (ht : t • u ∈ e.target) :
    let γ := fun s : ℝ => e.symm (s • u)
    MDifferentiableAt 𝓘(ℝ,ℝ) I γ t ∧
      euler e (γ t) = t • (mfderiv 𝓘(ℝ,ℝ) I γ t (1 : ℝ)) := by
  have c : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (fun s : ℝ => s • u) :=
    contMDiff_id.smul contMDiff_const
  have d := ((e.symm.contMDiffOn_toFun.contMDiffAt (e.open_target.mem_nhds ht)).mdifferentiableAt
    one_ne_zero).comp t (c.mdifferentiableAt (by simp))
  refine ⟨d,euler_velocity (u := u) (e.map_target ht) d ?_⟩
  filter_upwards [c.continuous.continuousAt.eventually (e.open_target.eventually_mem ht)] with s hs
  exact e.right_inv hs

omit [CompleteSpace E] [IsManifold I ∞ M] [I.Boundaryless] in
theorem small_rays_vanish {p : M} (hp : p ∈ e.source) (ep : e p = 0)
    {F : E → M → ℝ}
    (h : ∀ᶠ z in 𝓝 p, ∀ u : E, MDifferentiableAt I 𝓘(ℝ,ℝ) (F u) z ∧
      mfderiv I 𝓘(ℝ,ℝ) (F u) z (euler e z) = (-2 : ℝ) * F u z) :
    ∀ᶠ x in 𝓝 p, ∀ u : E, F u x = 0 := by
  filter_upwards [small_rays hp ep h, e.open_source.mem_nhds hp] with x hx hs
  intro u
  let γ := fun s : ℝ => e.symm (s • e x)
  have eq : γ 1 = x := by unfold γ; rw [one_smul]; exact e.left_inv hs
  have r := vanish_along (F := F u) (γ := γ) (R := euler e)
    (fun t ht => (chart_ray (hx t ht).1).1) (fun t ht => (chart_ray (hx t ht).1).2)
    (fun t ht => (hx t ht).2 u)
  rwa [eq] at r

end AncientKRF.Flat

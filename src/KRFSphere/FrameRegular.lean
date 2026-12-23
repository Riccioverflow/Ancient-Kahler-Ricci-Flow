import KRFSphere.FrameLimit

/-! # A single smoothness threshold on the whole preimage of a compact set -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Calculus.MapConvergence

namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {J : TangentJ 𝓘(ℝ,E) M} {V : ℕ → TangentJ 𝓘(ℝ,E) M}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
local notation "I₁" => 𝓘(ℝ,E)
local notation "I₂" => 𝓘(ℝ,D)

variable {A : D → M} {x : D} {a : M}

theorem readJ_smooth_at (h : ∀ y, IsLocalDiffeomorphAt I₂ I₁ ∞ A y)
    (ha : A x ∈ (extChartAt I₁ a).source)
    (hc : ContDiffAt ℝ ∞ (Parallel.matrix J a) (extChartAt I₁ a (A x))) :
    ContDiffAt ℝ ∞ (readJ A J) x := by
  have hp := (frames_smooth (h x) ha).prodMk (hc.comp x (frame_base (h x) ha))
  apply (rotateFrame_smooth.contDiffAt.comp x hp).congr_of_eventuallyEq
  filter_upwards [(h x).contMDiffAt.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source _).mem_nhds ha)] with y hy
  exact readJ_frame (h y) hy J

theorem readJ_smooth (h : Parallel.SmoothCharts V J)
    (hA : ∀ y, IsLocalDiffeomorphAt I₂ I₁ ∞ A y)
    {T : Set D} {K : Set M} (hk : IsCompact K) (hm : MapsTo A T K) :
    ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (readJ A (V i)) T := by
  obtain ⟨b,U,hs,hu⟩ := h
  let P (i : ℕ) (x : M) := ∃ a : M, x ∈ (extChartAt I₁ a).source ∧
    ContDiffAt ℝ ∞ (Parallel.matrix (V i) a) (extChartAt I₁ a x)
  have H : ∀ᶠ z : ℕ × M in atTop ×ˢ 𝓝ˢ K, P z.1 z.2 := by
    apply hk.mem_prod_nhdsSet_of_forall
    intro x _
    obtain ⟨m,hx,hy⟩ := hu x
    have hv : (extChartAt I₁ (b m)).source ∩ (extChartAt I₁ (b m)) ⁻¹' U m ∈ 𝓝 x :=
      inter_mem ((isOpen_extChartAt_source _).mem_nhds hx)
        ((continuousAt_extChartAt' hx).preimage_mem_nhds ((hs m).1.mem_nhds hy))
    change ∀ᶠ z : ℕ × M in atTop ×ˢ 𝓝 x, P z.1 z.2
    filter_upwards [tendsto_fst.eventually (hs m).2.2.1,tendsto_snd.eventually hv] with z hz hz'
    exact ⟨b m,hz'.1,hz.contDiffAt ((hs m).1.mem_nhds hz'.2)⟩
  filter_upwards [H.curry] with i hi y hy
  obtain ⟨a,ha,hc⟩ := hi.self_of_nhdsSet _ (hm hy)
  exact (readJ_smooth_at hA ha hc).contDiffWithinAt

end AncientKRF.Sphere.Dolbeault
end

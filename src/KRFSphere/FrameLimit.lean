import KRFSphere.Frame

/-! # Smooth convergence in any fixed local parametrization -/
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

theorem readJ_convergence (h : Parallel.SmoothCharts V J)
    (hA : ∀ y, IsLocalDiffeomorphAt I₂ I₁ ∞ A y) (T : Set D) :
    MapCInfConvergenceOnCompacts T (fun i => readJ A (V i)) (readJ A J) := by
  classical
  obtain ⟨b,U,hs,hu⟩ := h
  apply MapCInfConvergenceOnCompacts.of_nhds
  intro y _
  obtain ⟨m,hx,hy⟩ := hu (A y)
  obtain ⟨ho,_,hf,hg,hc⟩ := hs m
  let c := extChartAt I₁ (b m) ∘ A
  have hn : A ⁻¹' (extChartAt I₁ (b m)).source ∩ c ⁻¹' U m ∈ 𝓝 y :=
    inter_mem ((hA y).contMDiffAt.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source _).mem_nhds hx))
      ((frame_base (hA y) hx).continuousAt.preimage_mem_nhds (ho.mem_nhds hy))
  obtain ⟨W,hw,how,hyw⟩ := mem_nhds_iff.mp hn
  have hc' : ContDiffOn ℝ ∞ c W :=
    fun z hz => (frame_base (hA z) (hw hz).1).contDiffWithinAt
  have hp : ContDiffOn ℝ ∞ (frames c) W :=
    fun z hz => (frames_smooth (hA z) (hw hz).1).contDiffWithinAt
  let R (i : ℕ) : E → E →L[ℝ] E :=
    if ContDiffOn ℝ ∞ (Parallel.matrix (V i) (b m)) (U m) then
      Parallel.matrix (V i) (b m) else Parallel.matrix J (b m)
  have he : ∀ᶠ i in atTop, R i = Parallel.matrix (V i) (b m) :=
    hf.mono (fun _ hi => ite_eq_left hi)
  have hr (i : ℕ) : ContDiffOn ℝ ∞ (R i) (U m) := by
    unfold R
    split
    · assumption
    exact hg
  have ht : MapCInfConvergenceOnCompacts (U m) R (Parallel.matrix J (b m)) :=
    hc.congr_eventually ho (he.mono (fun _ hi z _ => congrFun hi z)) (Set.eqOn_refl _ _)
  have hv := evaluate_convergence (b := c) (p := frames c) (eval := rotateFrame)
    how ho hc' hp (fun _ hz => (hw hz).2) ht hr hg rotateFrame_smooth
  refine ⟨W,how.mem_nhds hyw,hv.congr_eventually how ?_ ?_⟩
  · filter_upwards [he] with i hi
    rw [hi]
    exact fun z hz => readJ_frame (hA z) (hw hz).1 _
  exact fun z hz => readJ_frame (hA z) (hw hz).1 _

end AncientKRF.Sphere.Dolbeault
end

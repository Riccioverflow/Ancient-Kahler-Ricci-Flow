import KRFRank.SprayFrame

/-! # Smooth convergence and local regularity of lifted structures -/
noncomputable section
open Bundle Manifold Filter Set Function
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection

namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] InnerProductSpace.complexToReal
variable {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {J : TangentJ 𝓘(ℝ,E) M} {V : ℕ → TangentJ 𝓘(ℝ,E) M}
  {Φ Ψ : Space F → M} {x : Space F} {a : M}
local notation "I₁" => 𝓘(ℝ,E)
local notation "I₃" => 𝓘(ℝ,Space F)
open DifferentialGeometry.Analysis.Calculus.MapConvergence

theorem Spray.limit [FiniteDimensional ℝ F] (hA : Spray J Φ) (h : Parallel.SmoothCharts V J) :
    MapCInfConvergenceOnCompacts (tube F) (fun i => sprayLift Φ (V i)) (fun _ => standard) := by
  classical
  obtain ⟨b,U,hs,hu⟩ := h
  apply MapCInfConvergenceOnCompacts.of_nhds
  intro y hy'
  obtain ⟨m,hx,hy⟩ := hu (Φ y)
  obtain ⟨ho,_,hf,hg,hc⟩ := hs m
  let c := extChartAt I₁ (b m) ∘ Φ
  have hn : Φ ⁻¹' (extChartAt I₁ (b m)).source ∩ c ⁻¹' U m ∈ 𝓝 y :=
    inter_mem ((hA.regular y).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source _).mem_nhds hx))
      ((hA.frame hx).continuousAt.preimage_mem_nhds (ho.mem_nhds hy))
  obtain ⟨W,hW,how,hyw⟩ := mem_nhds_iff.mp (inter_mem (open_tube.mem_nhds hy') hn)
  have hw : W ⊆ Φ ⁻¹' (extChartAt I₁ (b m)).source ∩ c ⁻¹' U m := fun _ hz => (hW hz).2
  have hc' : ContDiffOn ℝ ∞ c W :=
    fun z hz => (hA.frame (hw hz).1).contDiffWithinAt
  have hp : ContDiffOn ℝ ∞ (fun z => liftData (fderiv ℝ c z)) W :=
    fun z hz => (hA.lift_frame_smooth (hW hz).1 (hw hz).1).contDiffWithinAt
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
  have hv := evaluate_convergence (b := c) (p := fun z => liftData (fderiv ℝ c z)) (eval := liftEval)
    how ho hc' hp (fun _ hz => (hw hz).2) ht hr hg liftEval_smooth
  refine ⟨W,how.mem_nhds hyw,hv.congr_eventually how ?_ ?_⟩
  · filter_upwards [he] with i hi
    rw [hi]
    exact fun z hz => hA.lift_frame (hW hz).1 (hw hz).1 _
  intro z hz
  have eq : sprayLift Φ J z = standard :=
    liftStructure_base (A := sprayLinear Φ z) (J := sprayEnd J (Φ z))
      (hA.holomorphic z (hW hz).1)
  exact eq.symm.trans (hA.lift_frame (hW hz).1 (hw hz).1 J)

theorem Spray.smooth_at (h : Spray J Φ) (hx : x ∈ tube F)
    (ha : Φ x ∈ (extChartAt I₁ a).source)
    {B : TangentJ I₁ M} (hc : ContDiffAt ℝ ∞ (Parallel.matrix B a) (extChartAt I₁ a (Φ x))) :
    ContDiffAt ℝ ∞ (sprayLift Φ B) x := by
  have hp := (h.lift_frame_smooth hx ha).prodMk (hc.comp x (h.frame ha))
  apply ((liftEval_smooth (F := F) (E := E)).contDiffAt.comp x hp).congr_of_eventuallyEq
  filter_upwards [open_tube.mem_nhds hx,(h.regular x).continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source _).mem_nhds ha)] with y hy hy'
  exact h.lift_frame hy hy' B

theorem Spray.smooth (hA : Spray J Φ) (h : Parallel.SmoothCharts V J) :
    ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (sprayLift Φ (V i)) (tube F) := by
  obtain ⟨K,hk,hm⟩ := hA.bounded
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
  exact (hA.smooth_at hy ha hc).contDiffWithinAt

end AncientKRF.Sphere.Dolbeault
end

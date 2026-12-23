import KRFCover.Rotate
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-! # A parallel complex structure on a connected manifold is fixed by its value at one point -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology NNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection

namespace AncientKRF.Parallel
set_option maxHeartbeats 700000

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Restrict the first-order linear system to a segment and apply ODE uniqueness. -/
private theorem along_segment {s : Set E} (hs : Convex ℝ s)
    {A : E → W →L[ℝ] E →L[ℝ] W} (ha : ContinuousOn A s)
    {f g : E → W} (hf : ∀ x ∈ s, HasFDerivAt f (A x (f x)) x)
    (hg : ∀ x ∈ s, HasFDerivAt g (A x (g x)) x)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) (he : f x = g x) : f y = g y := by
  let c : ℝ → E := AffineMap.lineMap x y
  have hc (t : ℝ) : HasDerivAt c (y-x) t := AffineMap.hasDerivAt_lineMap
  have hm : MapsTo c (Icc 0 1) s := hs.mapsTo_lineMap hx hy
  let B (t : ℝ) := (ContinuousLinearMap.apply ℝ W (y-x)).comp (A (c t))
  have hB : ContinuousOn B (Icc 0 1) :=
    continuousOn_const.clm_comp (ha.comp (fun t _ => (hc t).continuousAt.continuousWithinAt) hm)
  obtain ⟨r,_,hr⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hB.nnNorm
  have hl (t : ℝ) (ht : t ∈ Ico 0 1) : LipschitzOnWith ‖B r‖₊ (B t) univ :=
    ((B t).lipschitzWith.weaken (hr (Ico_subset_Icc_self ht))).lipschitzOnWith
  have hf' (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt (f ∘ c) (B t (f (c t))) t := (hf _ (hm ht)).comp_hasDerivAt t (hc t)
  have hg' (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt (g ∘ c) (B t (g (c t))) t := (hg _ (hm ht)).comp_hasDerivAt t (hc t)
  have hu := ODE_solution_unique_of_mem_Icc_right (v := fun t => ⇑(B t))
    (s := fun _ => univ) (f := f ∘ c) (g := g ∘ c) hl
    (fun t ht => (hf' t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf' t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => trivial)
    (fun t ht => (hg' t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg' t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => trivial)
    (by simpa [c] using he)
  simpa [c] using hu (right_mem_Icc.mpr zero_le_one)

variable [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {g : SmoothRiemannianMetric I M} {J K : TangentJ I M}

theorem kahler_unique [PreconnectedSpace M] (hj : IsKahler g J) (hk : IsKahler g K)
    {p : M} (hp : J p = K p) : J = K := by
  have hloc : IsLocallyConstant (fun x => J x = K x) := by
    apply ((IsLocallyConstant.tfae (fun x => J x = K x)).out 1 2).mpr
    intro x
    let e := extChartAt I x
    have hx : x ∈ chartLeviCivitaGoodSet (I := I) x := by
      rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
      exact mem_extChartAt_source x
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (show IsOpen (region I x) from isOpen_interior)
      (e x) (chartLeviCivitaGoodSet_extChartAt_mem_interior hx)
    have hu {a b : M} (ha : a ∈ chartLeviCivitaGoodSet (I := I) x)
        (hb : b ∈ chartLeviCivitaGoodSet (I := I) x)
        (ha' : e a ∈ Metric.ball (e x) r) (hb' : e b ∈ Metric.ball (e x) r)
        (he : J a = K a) : J b = K b := by
      have hm : matrix J x (e a) = matrix K x (e a) := by
        ext w
        rw [matrix_at J ha,matrix_at K ha,he]
      have h := along_segment (convex_ball (e x) r)
        ((action_smooth (gamma_smooth g x)).continuousOn.mono hs)
        (fun _ hv => equation_on_chart (hs hv) (Cover.parallel_at hj _))
        (fun _ hv => equation_on_chart (hs hv) (Cover.parallel_at hk _)) ha' hb' hm
      ext v
      apply Function.LeftInverse.injective (g := trivFromE I x b) (from_to hb)
      rw [← matrix_vector J hb,← matrix_vector K hb,h]
    have ho : IsOpen (chartLeviCivitaGoodSet (I := I) x) := by
      rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
      exact isOpen_extChartAt_source _
    have hc : ContinuousAt e x := continuousAt_extChartAt x
    filter_upwards [ho.mem_nhds hx,hc.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)] with y hy hy'
    exact propext ⟨hu hy hx hy' (Metric.mem_ball_self hr),hu hx hy (Metric.mem_ball_self hr) hy'⟩
  funext y
  exact Eq.mp (hloc.apply_eq_of_preconnectedSpace p y) hp

end AncientKRF.Parallel
end

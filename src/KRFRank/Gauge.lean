import KRFSplitting.Distribution
import KRFPast.Inclusive

/-! # An isometric gauge on the closed ancient half-line -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 900000

open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open Set Filter
open scoped Topology
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}

structure PastGauge (S : SolutionFamily (I := I) (M := M)) where
  U : ℝ → ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x
  initial : ∀ x, U 0 x = ContinuousLinearEquiv.refl ℝ (TangentSpace I x)
  smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun p : ℝ × M => (⟨p.2, (U p.1 p.2).toContinuousLinearMap⟩ :
      TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))) (Iic 0 ×ˢ univ)
  smooth_inv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun p : ℝ × M => (⟨p.2, (U p.1 p.2).symm.toContinuousLinearMap⟩ :
      TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))) (Iic 0 ×ˢ univ)
  slice : ∀ t, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x : M => (⟨x, (U t x).toContinuousLinearMap⟩ :
      TotalSpace (E →L[ℝ] E) (fun y => TangentSpace I y →L[ℝ] TangentSpace I y)))

  slice_inv : ∀ t, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x : M => (⟨x, (U t x).symm.toContinuousLinearMap⟩ :
      TotalSpace (E →L[ℝ] E) (fun y => TangentSpace I y →L[ℝ] TangentSpace I y)))
  ode : ∀ t < 0, ∀ x v, HasDerivAt (fun s => U s x v) (ricciSharp (S.metric t) x (U t x v)) t
  iso : ∀ t ≤ 0, ∀ x v w, (S.metric t).inner x (U t x v) (U t x w) = (S.metric 0).inner x v w

variable [SigmaCompactSpace M]

theorem AncientFlow.past_gauge (F : AncientFlow I M) : Nonempty (PastGauge F.S) := by
  let ι₀ := fun x : M => ContinuousLinearEquiv.refl ℝ (TangentSpace I x)
  have hi : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (ι₀ x).toContinuousLinearMap⟩ :
        TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))) :=
    contMDiff_id.clm_bundle_id
  have hflow (t : ℝ) (ht : t ∈ Iic 0) (x : M) (v w : TangentSpace I x) :
      HasDerivWithinAt (fun s => (F.S.metric s).inner x v w)
        (-2 * ricciTensor (F.S.metric t) x v w) (Iic 0) t := by
    rw [← metricRicciAt_apply_eq_ricciTensor]
    exact F.equation t ht x v w
  obtain ⟨U,h0,hu,hv,hd,hm⟩ := exists_metric_freezing_isometry_of_hasDerivWithinAt_ricci
    (F := E) (V := TangentSpace I) ordConnected_Iic (show (0:ℝ) ∈ Iic 0 by simp)
    F.S.metric F.smooth hflow (F.S.metric 0).toRiemannianMetric ι₀ hi (fun _ _ _ => rfl)
  let B (t : ℝ) := U (min t 0)
  have hb (t : ℝ) (ht : t ≤ 0) : B t = U t := by simp [B,ht]
  refine ⟨⟨B,by simpa only [hb 0 le_rfl] using h0,?_,?_,?_,?_,?_,?_⟩⟩
  · exact hu.congr (fun p hp => by rw [hb p.1 hp.1])
  · exact hv.congr (fun p hp => by rw [hb p.1 hp.1])
  · intro t
    rw [← contMDiffOn_univ]
    exact hu.comp ((contMDiff_const (c := min t 0)).prodMk contMDiff_id).contMDiffOn
      (fun x _ => ⟨mem_Iic.mpr (min_le_right t 0),mem_univ x⟩)
  · intro t
    rw [← contMDiffOn_univ]
    exact hv.comp ((contMDiff_const (c := min t 0)).prodMk contMDiff_id).contMDiffOn
      (fun x _ => ⟨mem_Iic.mpr (min_le_right t 0),mem_univ x⟩)
  · intro t ht x v
    rw [hb t ht.le]
    apply ((hd x v t ht.le).hasDerivAt (Iic_mem_nhds ht)).congr_of_eventuallyEq
    filter_upwards [Iic_mem_nhds ht] with r hr
    rw [hb r hr]
  · intro t ht
    rw [hb t ht]
    exact hm t ht

omit [I.Boundaryless] in
theorem AncientFlow.sharp_smooth (F : AncientFlow I M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : ℝ × M => (⟨p.2, ricciSharp (F.S.metric p.1) p.2⟩ :
        TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
      (Iic 0 ×ˢ univ) := by
  have hv := metricGaugeVelocityWithin_contMDiffOn (g := F.S.metric) F.smooth (uniqueDiffOn_Iic 0)
  apply hv.congr
  intro p hp
  congr 1
  symm
  apply metricGaugeVelocityWithin_eq_ricciSharp_of_hasDerivWithinAt F.S.metric
    (uniqueDiffOn_Iic 0 _ hp.1) p.2 ((F.smooth p hp).of_le (by simp))
  intro v w
  rw [← metricRicciAt_apply_eq_ricciTensor]
  exact F.equation _ hp.1 p.2 v w

end AncientKRF
end

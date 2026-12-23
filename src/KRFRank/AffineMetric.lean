import KRFRank.RicciTime

/-! # Integrating the Ricci variation up to the closed endpoint -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I


theorem affine_past {f r : ℝ → ℝ}
    (hf : ∀ t ≤ (0:ℝ), HasDerivWithinAt f (-2 * r t) (Iic 0) t)
    (hr : ∀ t < (0:ℝ), HasDerivAt r 0 t) :
    ∀ t ≤ (0:ℝ), r t = r 0 ∧ f t = f 0 - 2 * t * r 0 := by
  let c := -2 * r (-1)
  have hr' {t : ℝ} (ht : t < 0) : r t = r (-1) :=
    isOpen_Iio.is_const_of_deriv_eq_zero (isPreconnected_Iio (a := (0:ℝ)))
      (fun s hs => (hr s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hr s hs).deriv) ht (show (-1:ℝ) < 0 by norm_num)
  have he (t : ℝ) (ht : t ≤ 0) : f t = f 0 + t * c := by
    have hd (s : ℝ) : HasDerivAt (fun u => u * c) c s := by
      simpa using (hasDerivAt_id' s).mul_const c
    have hc : ContinuousOn (fun s => f s - s * c) (Icc t 0) :=
      fun s hs => ((hf s hs.2).continuousWithinAt.mono Icc_subset_Iic_self).sub
        (hd s).continuousAt.continuousWithinAt
    have hz (s : ℝ) (hs : s ∈ Ico t 0) :
        HasDerivWithinAt (fun u => f u - u * c) 0 (Ici s) s := by
      apply (((hf s hs.2.le).hasDerivAt (Iic_mem_nhds hs.2)).sub
        (hd s)).hasDerivWithinAt.congr_deriv
      rw [hr' hs.2,sub_self]
    have h := constant_of_has_deriv_right_zero hc hz 0 (right_mem_Icc.mpr ht)
    linarith
  have hc (t : ℝ) (ht : t ≤ 0) : -2 * r t = c := by
    have hd : HasDerivAt (fun s => f 0 + s * c) c t := by
      simpa using ((hasDerivAt_id' t).mul_const c).const_add (f 0)
    have h : HasDerivWithinAt f c (Iic 0) t :=
      hd.hasDerivWithinAt.congr_of_mem he ht
    exact ((hf t ht).derivWithin (uniqueDiffOn_Iic 0 t ht)).symm.trans
      (h.derivWithin (uniqueDiffOn_Iic 0 t ht))
  intro t ht
  refine ⟨by linarith only [hc t ht,hc 0 le_rfl],?_⟩
  rw [he t ht,← hc 0 le_rfl]
  ring

variable [SigmaCompactSpace M] {F : AncientFlow I M}

theorem affine_metric_of_scalar (hk : F.Kahler J) (hb : F.HasBK J)
    (hs : ∀ t < (0:ℝ), ∀ x y, F.S.scalar t x = F.S.scalar t y)
    {t : ℝ} (ht : t ≤ 0) (x : M) (v w : TangentSpace I x) :
    ricciTensor (F.S.metric t) x v w = ricciTensor (F.S.metric 0) x v w ∧
      (F.S.metric t).inner x v w =
        (F.S.metric 0).inner x v w - 2 * t * ricciTensor (F.S.metric 0) x v w := by
  have hd (u : TangentSpace I x) :
      ricciTensor (F.S.metric t) x u u = ricciTensor (F.S.metric 0) x u u ∧
      (F.S.metric t).inner x u u =
        (F.S.metric 0).inner x u u - 2 * t * ricciTensor (F.S.metric 0) x u u := by
    by_cases hu : u = 0
    · simp [hu]
    let : Nontrivial E := ⟨u,0,hu⟩
    let : NeZero (Module.finrank ℝ E) := ⟨(Module.finrank_pos (R := ℝ) (M := E)).ne'⟩
    refine affine_past (r := fun s => ricciTensor (F.S.metric s) x u u)
      (f := fun s => (F.S.metric s).inner x u u) ?_ ?_ t ht
    · intro s h
      simpa only [metricRicciAt_apply_eq_ricciTensor] using F.equation s h x u u
    intro s h
    apply ricci_time_zero (F := F) h (hk s h.le) (hb s h.le x)
    have h₀ : F.S.scalar s = fun _ => F.S.scalar s x := funext fun y => hs s h y x
    intro y
    rw [h₀,gradientFun_const]
  have ha := hd (v + w)
  simp only [map_add,add_apply,ricciTensor_symm (F.S.metric t) x w v,
    ricciTensor_symm (F.S.metric 0) x w v,(F.S.metric t).symm x w v,
    (F.S.metric 0).symm x w v] at ha
  constructor <;> linarith only [ha.1,ha.2,(hd v).1,(hd v).2,(hd w).1,(hd w).2]

end AncientKRF.TwoPlanes
end

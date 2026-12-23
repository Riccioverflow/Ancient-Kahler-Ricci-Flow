import KRFExperiment.Flow
import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
import DifferentialGeometry.Geometry.Metric.Euclidean.Curvature

/-! # Ricci nonnegativity and time monotonicity without a global curvature bound -/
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

theorem sectional_trace (g : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    ∑ i, paperRm g x v (e i) v (e i) = metricRicciAt g x (vec2 v v) := by
  have a := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  rw [metricRicciAt_apply_eq_ricciTensor, ricciTensor_eq_orthonormal_trace g x v v e he]
  apply Finset.sum_congr rfl
  intro i _
  have eq : metricRm04StandardAt g x (e i) v v (e i) =
      -metricRm04StandardAt g x v (e i) v (e i) := a.anti_first _ _ _ _
  rw [paperRm, ← eq, eq_inner_riem]
  exact g.symm x _ _

theorem ricci_nonneg (hk : IsKahler g J) (x : M) (hb : BKAt g J x) (v : TangentSpace I x) :
    0 ≤ metricRicciAt g x (vec2 v v) := by
  let e := smoothOrthoFrameBasis g x
  have he (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (e i) (e j) = if i = j then 1 else 0 := by
    have : NeZero (Module.finrank ℝ E) :=
      ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
    simp only [e, smoothOrthoFrameBasis_apply]
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  have hj (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (J x (e i)) (J x (e j)) = if i = j then 1 else 0 :=
    (hk.orthogonal x _ _).trans (he i j)
  have alg := hk.identities x
  have b := (complexBK_iff alg).mp hb
  have s := Finset.sum_nonneg (s := Finset.univ) (fun i _ => b v (e i))
  simp_rw [alg.b_sectional] at s
  rw [Finset.sum_add_distrib, sectional_trace g x v e he] at s
  have r := sectional_trace g x v (J x ∘ e) hj
  simp only [Function.comp_apply] at r
  rw [r] at s
  linarith

theorem scalar_zero_iff_flat (hk : IsKahler g J) (x : M) (hb : BKAt g J x) :
    metricScalarAt g x = 0 ↔ metricRm04At g x = 0 := by
  constructor
  · intro h
    have est := (pointwise_pinching hk x hb).2
    rw [h, mul_zero] at est
    apply (FiberMetric.normSq0S_eq_zero_iff g x 4 _).mp
    have t := congrArg (fun z : ℝ => z^2) (le_antisymm est (Real.sqrt_nonneg _))
    simpa only [rmNorm, Real.sq_sqrt (FiberMetric.normSq0S_nonneg _ _ _ _),
      zero_pow (by decide : 2 ≠ 0)] using t
  · exact metricScalarAt_eq_zero_of_metricRm04At_eq_zero g x

variable [SigmaCompactSpace M] {F : AncientFlow I M} {a b : ℝ}

theorem AncientFlow.metric_antitone (hk : F.Kahler J) (hb : F.HasBK J)
    (hab : a ≤ b) (hb0 : b ≤ 0) (x : M) (v : TangentSpace I x) :
    (F.S.metric b).inner x v v ≤ (F.S.metric a).inner x v v := by
  have hder (s : ℝ) (hs : s ∈ Set.Ioo a b) (y : M) (u w : TangentSpace I y) :=
    (F.equation s (hs.2.le.trans hb0) y u w).mono
      (show Set.Ioo a b ⊆ Set.Iic 0 from fun _ hr => hr.2.le.trans hb0)
  have hric (s : ℝ) (hs : s ∈ Set.Ioo a b) (y : M) (u : TangentSpace I y) :
      -(0 : ℝ) * (F.S.metric s).inner y u u ≤ metricRicciAt (F.S.metric s) y (vec2 u u) := by
    rw [neg_zero, zero_mul]
    exact ricci_nonneg (hk s (hs.2.le.trans hb0)) y (hb s (hs.2.le.trans hb0) y) u
  have c : ContinuousOn (fun s => (F.S.metric s).inner x v v) (Set.Icc a b) :=
    fun s hs => (F.equation s (hs.2.trans hb0) x v v).continuousWithinAt.mono
      (fun _ hr => hr.2.trans hb0)
  simpa using inner_le_exp_mul_of_ricci_lower_bound F.S.metric hab hder hric x v c

theorem AncientFlow.distance_antitone (hk : F.Kahler J) (hb : F.HasBK J)
    (hab : a ≤ b) (hb0 : b ≤ 0) (x y : M) :
    riemannianEDistOf (F.S.metric b) x y ≤ riemannianEDistOf (F.S.metric a) x y := by
  rw [edistOf_iInf, edistOf_iInf]
  exact iInf_mono fun _ => iInf_mono fun _ => MeasureTheory.lintegral_mono fun _ =>
    ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (metric_antitone hk hb hab hb0 _ _))

end AncientKRF
end

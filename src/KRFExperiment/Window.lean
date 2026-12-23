import KRFExperiment.Smooth
import KRFExperiment.TraceBound
import KRFExperiment.PointPicking

/-!
# First part of Lemma 3.2 in the revision

These are genuine parabolically rescaled metrics. The time intervals are
closed and can have arbitrarily large radius. No injectivity or convergence
assumption enters the selection.
-/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.SolutionBasic

namespace AncientKRF
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

structure NormalizedWindow (S : SolutionFamily (I := I) (M := M)) (J : TangentJ I M)
    (p : M) (κ A η : ℝ) : Prop where
  base : S.scalar 0 p = 1
  smooth : JointSmooth S (Set.Icc (-A) A)
  complete : ∀ s : ℝ, |s| ≤ A → RiemannianMetricComplete (S.metric s)
  kahler : ∀ s : ℝ, |s| ≤ A → IsKahler (S.metric s) J
  bk : ∀ s : ℝ, |s| ≤ A → ∀ x, BKAt (S.metric s) J x
  nc : ∀ s : ℝ, |s| ≤ A → SliceNoncollapsed (S.metric s) κ
  equation : ∀ s : ℝ, |s| ≤ A → ∀ (x : M) (u v : TangentSpace I x),
    HasDerivAt (fun z => (S.metric z).inner x u v)
      (-2 * metricRicciAt (S.metric s) x (vec2 u v)) s
  scalar : ∀ s : ℝ, |s| ≤ A → ∀ y, 0 ≤ S.scalar s y ∧ S.scalar s y ≤ 1 + η
  curvature : ∀ s : ℝ, |s| ≤ A → ∀ y,
    rmNorm (S.metric s) y ≤ 2 * (Module.finrank ℝ E : ℝ)^2 * (1 + η)

namespace AncientFlow
variable [I.Boundaryless] [BoundarylessManifold I M]
  {F : AncientFlow I M} {J : TangentJ I M} {κ : ℝ}

theorem KappaSolution.select (h : F.KappaSolution J κ) (fail : ¬ F.IsTypeI)
    {A η : ℝ} (ha : 0 < A) (he : 0 < η) :
    ∃ t < 0, ∃ p : M, 0 < F.S.scalar t p ∧ A < -t * F.S.scalar t p ∧
      ∀ s : ℝ, |s| ≤ A → t + s / F.S.scalar t p < 0 ∧
        ∀ y, F.S.scalar (t + s / F.S.scalar t p) y ≤ (1+η) * F.S.scalar t p := by
  obtain ⟨B,hB,bd⟩ := h.bounded
  have bad (D : ℝ) (hD : 0 < D) : ∃ t ≤ 0, ∃ x, D < (1 + |t|) * rmNorm (F.S.metric t) x := by
    by_contra! habs
    refine fail ⟨D,hD,fun t ht x => ?_⟩
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact habs t ht x
  let n : ℝ := Module.finrank ℝ E
  have pin (t : ℝ) (ht : t ≤ 0) (x : M) :
      rmNorm (F.S.metric t) x ≤ (2*n^2+1) * F.S.scalar t x :=
    (h.curvature ht x).2.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (h.curvature ht x).1)
  have upper (t : ℝ) (ht : t ≤ 0) (x : M) : F.S.scalar t x ≤ n^2 * B :=
    (scalar_le_norm _ _).trans (mul_le_mul_of_nonneg_left (bd t ht x) (sq_nonneg _))
  have unbd := typeII_scalar (K := fun t => rmNorm (F.S.metric t)) hB
    (show 0 < 2*n^2+1 by positivity) bd pin bad
  obtain ⟨T,t,p,hq,_,large,win⟩ := two_sided_selection
    (fun _ ht x => (h.curvature ht x).1) upper unbd ha he
  have ht : t < 0 := by
    have := (win 0 (by simpa using ha.le)).2.1
    simpa using this
  exact ⟨t,ht,p,hq,large,fun s hs => (win s hs).2⟩

theorem KappaSolution.window (h : F.KappaSolution J κ) (fail : ¬ F.IsTypeI)
    {A η : ℝ} (ha : 0 < A) (he : 0 < η) :
    ∃ t < 0, ∃ p : M, ∃ hq : 0 < F.S.scalar t p,
      A < -t * F.S.scalar t p ∧ NormalizedWindow (F.zoom t hq) J p κ A η := by
  obtain ⟨t,ht,p,hq,large,w⟩ := h.select fail ha he
  have neg (s : ℝ) (hs : |s| ≤ A) := (w s hs).1
  have kah (s : ℝ) (hs : |s| ≤ A) : IsKahler ((F.zoom t hq).metric s) J :=
    (h.kahler _ (neg s hs).le).scale hq
  have bk (s : ℝ) (hs : |s| ≤ A) (x : M) : BKAt ((F.zoom t hq).metric s) J x :=
    (h.bk _ (neg s hs).le x).scale (h.kahler _ (neg s hs).le) hq
  have upper (s : ℝ) (hs : |s| ≤ A) (x : M) : (F.zoom t hq).scalar s x ≤ 1 + η := by
    rw [F.zoom_scalar, ← div_eq_inv_mul, div_le_iff₀ hq]
    exact (w s hs).2 x
  refine ⟨t,ht,p,hq,large,?_,?_,fun s hs => (F.complete _ (neg s hs).le).scaleMetric _ hq,
    kah,bk,?_,fun s hs => F.zoom_equation t hq (neg s hs),?_,?_⟩
  · rw [F.zoom_scalar, zero_div, add_zero, inv_mul_cancel₀ hq.ne']
  · exact F.zoom_smooth t hq _ (fun s hs => (neg s (abs_le.mpr hs)).le)
  · intro s hs
    exact (noncollapse_scale_iff _ hq κ).mpr (h.nc _ (neg s hs).le)
  · intro s hs x
    exact ⟨(pointwise_pinching (kah s hs) x (bk s hs x)).1, upper s hs x⟩
  · intro s hs x
    exact (pointwise_pinching (kah s hs) x (bk s hs x)).2.trans
      (mul_le_mul_of_nonneg_left (upper s hs x) (by positivity))

end AncientFlow
end AncientKRF
end

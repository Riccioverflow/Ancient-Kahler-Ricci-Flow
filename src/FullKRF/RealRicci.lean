import FullKRF.RealData
import KRFPast.Inclusive
import DifferentialGeometry.Geometry.Curvature.Bounds.RicciRiemannNorm
import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AdditiveDistance

/-! # Ricci bounds and short-interval distance control under weak PIC₂ -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

def Nonflat (F : AncientFlow (𝓡 n) M) : Prop :=
  ∃ t ≤ (0:ℝ), ∃ x, metricRm04At (F.S.metric t) x ≠ 0

theorem Nonflat.two_le (h : Nonflat F) : 2 ≤ n := by
  obtain ⟨t,_,x,hx⟩ := h
  by_contra! hn
  exact hx (metricRm04At_eq_zero_of_finrank_le_one _
    (by rw [finrank_euclideanSpace_fin]; omega) x)

omit [SigmaCompactSpace M] in
theorem PIC2.ricci (x : M) (h : PIC2 (paperRm G x)) (v : TangentSpace (𝓡 n) x) :
    0 ≤ metricRicciAt G x (vec2 v v) := by
  let e := smoothOrthoFrameBasis G x
  have he (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
      G.inner x (e i) (e j) = if i = j then 1 else 0 := by
    let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
    simp only [e,smoothOrthoFrameBasis_apply]
    exact smoothOrthoFrame_orthonormal_at_center G x i j
  rw [← sectional_trace G x v e he]
  exact Finset.sum_nonneg fun i _ => h.plane (Eternal.algebraic _ _) v (e i)

def sliceDist (F : AncientFlow (𝓡 n) M) (t : ℝ) (x y : M) : ℝ :=
  (riemannianEDistOf (F.S.metric t) x y).toReal

variable {C : ℝ} [ConnectedSpace M]

theorem WeakPIC2.distance_window (h : WeakPIC2 F) (hn : 2 ≤ n) (hC : 0 < C)
    (hb : ∀ r ≤ (0:ℝ), ∀ x, rmNorm (F.S.metric r) x ≤ C / (1 + |r|))
    (hst : s ≤ t) (ht : t ≤ 0) (x y : M) :
    0 ≤ sliceDist F s x y - sliceDist F t x y ∧
      sliceDist F s x y - sliceDist F t x y ≤
        (10/3:ℝ) * ((n:ℝ)-1) * Real.sqrt ((n:ℝ)*C / (1 + |t|)) * (t-s) := by
  let D := (n:ℝ)*C / (1 + |t|)
  have hd : 0 ≤ D := by unfold D; positivity
  have hr (r : ℝ) (hr : r ∈ Icc s t) (z : M) (w : TangentSpace (𝓡 n) z) :
      0 ≤ F.S.ricciAt r z (vec2 w w) ∧ F.S.ricciAt r z (vec2 w w) ≤
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)):ℝ)-1) * D * (F.S.metric r).inner z w w := by
    have hr0 := hr.2.trans ht
    refine ⟨(h r hr0 z).ricci z w,?_⟩
    change metricRicciAt (F.S.metric r) z (vec2 w w) ≤ _
    rw [metricRicciAt_apply_eq_ricciTensor]
    apply (le_abs_self _).trans
    apply (abs_ricciTensor_apply_le_finrank_mul_norm (F.S.metric r) z w).trans
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg _ _ _)
    rw [finrank_euclideanSpace_fin]
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    refine le_trans ?_ (le_mul_of_one_le_left hd (by linarith))
    change (n:ℝ) * rmNorm (F.S.metric r) z ≤ D
    unfold D
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply (hb r hr0 z).trans
    exact div_le_div_of_nonneg_left hC.le (by positivity)
      (by rw [abs_of_nonpos ht,abs_of_nonpos hr0]; linarith [hr.2])
  have he := ricciFlow_additive_distance_bound_of_ricci_upper F.S F.onPast
    (by rw [finrank_euclideanSpace_fin]; exact hn) inferInstance hst hd
    (fun _ hu => hu.2.trans ht) (fun _ hu => hu.2.trans_le ht)
    (fun r hu => F.complete r (hu.2.trans ht)) hr x y
  rw [finrank_euclideanSpace_fin] at he
  exact he

end Paper
end AncientKRF
end

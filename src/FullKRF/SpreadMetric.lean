import FullKRF.SpreadDamping
import FullKRF.SpreadPersistence

/-! # Time distortion on balls satisfying the final scalar curvature test -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M}

namespace ScalarSpread
open RealPropagation
open Propagation
open Harnack hiding clock penalty
open Harnack.Height Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 1100000
variable [SigmaCompactSpace M] {F : AncientFlow I M} {K a b L B T : ℝ}

variable {q w P Z A c : ℝ} {N : ℕ}

variable {m : ℕ}

private theorem damped {u : ℝ → ℝ} (hm : 0 < m) (hA : 0 < A) (hr : 0 < r)
    (ht : t ≤ 0) (hb : 1-t ≤ r^2)
    (hu : ContinuousOn u (Icc (t-r^2) t)) (hp : 0 ≤ u t)
    (hd : ∀ s ∈ Ioo (t-r^2) t, ∃ v : ℝ, HasDerivAt u v s ∧
      0 ≤ 2 * (gain m A r s / (1-s)) * u s + v) :
    u (t-r^2) ≤ loss m A * u t := by
  let w (s : ℝ) := damping m A r s * u s
  have hc : ContinuousOn w (Icc (t-r^2) t) :=
    ContinuousOn.mul (f := damping m A r)
      (fun _ hs => (damping_deriv hm hA hr (hs.2.trans ht)).continuousAt.continuousWithinAt) hu
  have hdiff (s : ℝ) (hs : s ∈ interior (Icc (t-r^2) t)) :
      ∃ v : ℝ, HasDerivAt w v s ∧ 0 ≤ v := by
    rw [interior_Icc] at hs
    obtain ⟨v,hv,he⟩ := hd s hs
    have h := damping_deriv hm hA hr (hs.2.le.trans ht)
    refine ⟨_,h.mul hv,?_⟩
    have hpos : 0 < damping m A r s := Real.exp_pos _
    linarith only [mul_nonneg hpos.le he]
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    (fun s hs => (hdiff s hs).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun s hs => (hdiff s hs).choose_spec.1.deriv.symm ▸ (hdiff s hs).choose_spec.2)
  have ha : t-r^2 ≤ t := sub_le_self _ (sq_nonneg _)
  have h : damping m A r (t-r^2) * u (t-r^2) ≤ u t :=
    (hmono ⟨le_rfl,ha⟩ ⟨ha,le_rfl⟩ ha).trans (mul_le_of_le_one_left hp (damping_small hA ht))
  have hpos : 0 < damping m A r (t-r^2) := Real.exp_pos _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (damping_bound hA hr ht hb) hp)
  rwa [le_inv_mul_iff₀ hpos]

variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]
  [T2Space (TangentBundle I M)]

theorem metric_bound (h : Nonneg F) (hi : F.IsTypeI) :
    ∃ L > (0:ℝ), ∀ t ≤ 0, ∀ r > (0:ℝ), 1-t ≤ r^2 → ∀ x, F.S.scalar t x ≤ 1/r^2 →
      ∀ v : TangentSpace I x, (F.S.metric (t-r^2)).inner x v v ≤ L*(F.S.metric t).inner x v v := by
  obtain ⟨m,hm,A,hA,hp⟩ := persistence h hi
  refine ⟨loss m A,Real.exp_pos _,fun t ht r hr hb x hx v => ?_⟩
  refine damped (u := fun s => (F.S.metric s).inner x v v)
    hm hA hr ht hb ?hc (metric_inner_self_nonneg _ _ _) ?_
  case hc =>
    intro s hs
    exact ((F.equation s (hs.2.trans ht) x v v).continuousWithinAt).mono
      (fun _ hz => hz.2.trans ht)
  · intro s hs
    have hs' := hs.2.trans_le ht
    have h₁ := (F.equation s hs'.le x v v).hasDerivAt (Iic_mem_nhds hs')
    have h₂ := gain_bound (r := r) (A := A) hm hs'.le (h s hs'.le x).scalar
      ((hp s t hs.2 ht x).trans (by
        have he : A*(1-s)*F.S.scalar t x ≤ A*(1-s)*(1/r^2) :=
          mul_le_mul_of_nonneg_left hx (mul_nonneg hA.le (by linarith))
        rwa [← mul_div_assoc,mul_one] at he))
    have h₃ := ((h s hs'.le x).diag v).trans
      (mul_le_mul_of_nonneg_right h₂ (metric_inner_self_nonneg _ _ _))
    rw [← metricRicciAt_apply_eq_ricciTensor] at h₃
    exact ⟨_,h₁,by linarith only [h₃]⟩

end ScalarSpread
end AncientKRF
end

import KRFControl.Point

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
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Harnack
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

local notation "N" => Module.finrank ℝ E
local notation "Idx" => Fin (Module.finrank ℝ E)

/-- A common bound in terms of the real dimension, the curvature bound,
and the unshifted coefficient bound from Shi's estimates. -/
def size (n : ℕ) (K B : ℝ) : ℝ :=
  (n:ℝ)^2 * B + (n:ℝ)^3 * B + (n:ℝ)^4 * K + n * ((n:ℝ)^4 * K) + n + 1

structure Coeff (g : SmoothRiemannianMetric I M) (x : M) (B : ℝ) : Prop where
  bounds : ∀ e : Module.Basis Idx ℝ (TangentSpace I x),
    (∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) →
    (∀ i j k, |pForm g x (e i) (e j) (e k)| ≤ B) ∧
    (∀ i j, |mBar g x (e i) (e j)| ≤ B)

theorem ricci_bound_unit {x : M} (h : IsKahler g J)
    (e : Module.Basis Idx ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    {w : TangentSpace I x} (hw : g.inner x w w = 1) :
    ricciTensor g x w w ≤ N * ((N:ℝ)^4 * rmNorm g x) := by
  rw [← metricRicciAt_apply_eq_ricciTensor,← sectional_trace g x w e he]
  calc
    _ ≤ ∑ _i : Idx, (N:ℝ)^4 * rmNorm g x := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h0 := (le_abs_self _).trans (k_vector h e he hw (e i))
      simpa only [kForm_eval,he,↓reduceIte,mul_one] using h0
    _ = _ := by simp

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem point_bounds (h : EternalKappaSolution S J κ) {a t : ℝ} (ht : a < t)
    (x : M) {K B : ℝ} (hk : 0 ≤ K) (hb : 0 ≤ B)
    (hr : rmNorm (S.metric t) x ≤ K) (hc : Coeff (S.metric t) x B) :
    RawBounds ((system h a).D t x) (ip (S.metric t) x) (t-a)⁻¹ (size N K B) := by
  let g := S.metric t
  let e := smoothOrthoFrameBasis g x
  have he (i j : Idx) : g.inner x (e i) (e j) = if i = j then 1 else 0 := by
    simp only [e,smoothOrthoFrameBasis_apply]
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  have hj := h.kahler t
  have hwc (w : TangentSpace I x) (hw : ip g x w w = 1) : Controlled e w 1 := by
    rw [ip_eval] at hw
    dsimp only [g] at hw
    simpa only [hw,Real.sqrt_one] using controlled hj e he w
  have c := hc.bounds e he
  have a2 : (N:ℝ)^2 * B ≤ size N K B := by
    unfold size
    linarith only [show 0 ≤ (N:ℝ)^3 * B + (N:ℝ)^4 * K + N*((N:ℝ)^4*K) + N + 1 by positivity]
  have a3 : (N:ℝ)^3 * B ≤ size N K B := by
    unfold size
    linarith only [show 0 ≤ (N:ℝ)^2 * B + (N:ℝ)^4 * K + N*((N:ℝ)^4*K) + N + 1 by positivity]
  have a4 : (N:ℝ)^4 * rmNorm g x ≤ size N K B := by
    refine (mul_le_mul_of_nonneg_left hr (by positivity)).trans ?_
    unfold size
    linarith only [show 0 ≤ (N:ℝ)^2 * B + (N:ℝ)^3 * B + N*((N:ℝ)^4*K) + N + 1 by positivity]
  have a5 : N * ((N:ℝ)^4 * rmNorm g x) ≤ size N K B := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by positivity))
      (by positivity)).trans ?_
    unfold size
    linarith only [show 0 ≤ (N:ℝ)^2 * B + (N:ℝ)^3 * B + (N:ℝ)^4 * K + N + 1 by positivity]
  refine ⟨by unfold size; positivity,?_,?_,?_⟩
  · intro w hw
    have m := bound_two (hwc w hw) (mBar g x) c.2
    rw [Fintype.card_fin] at m
    have m' := abs_le.mp (m.trans a2)
    have p : 0 ≤ ricciTensor g x w w := by
      rw [← metricRicciAt_apply_eq_ricciTensor]
      exact ricci_nonneg hj x (h.bk t x) w
    have p' := (ricci_bound_unit hj e he hw).trans a5
    have h0 := inv_nonneg.mpr (sub_nonneg.mpr ht.le)
    change -_ ≤ mForm (clock a t) g x w w ∧ mForm (clock a t) g x w w ≤ _
    rw [mForm_decompose g x w ht]
    constructor
    · exact m'.1.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) p))
    · linarith only [m'.2,mul_le_mul_of_nonneg_left p' h0,mul_nonneg h0 p]
  · intro w v hw
    have m := bound_three (hwc w hw) (controlled hj e he v) (pForm g x) c.1
    rw [Fintype.card_fin] at m
    exact m.trans (mul_le_mul_of_nonneg_right a3 (Real.sqrt_nonneg _))
  · intro w v hw
    exact (k_vector hj e he hw v).trans
      (mul_le_mul_of_nonneg_right a4 ((euclidean hj x).nonneg v))

end Harnack
end AncientKRF

import KRFPropagation.Polynomial
import KRFPropagation.Clock
import KRFPropagation.Budget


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

namespace Propagation
open Harnack Harnack.Height Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 950000

/-- η is positive only on balls of controlled radius, and stays large in the core. -/
def front (L B : ℝ) (d : ℝ → M → ℝ) (s : ℝ) (y : M) :=
  (L * clock s + 2*B) + (-B) * profile (B⁻¹*d s y)

structure Lower (S : SolutionFamily (I := I) (M := M)) (w : ℝ → M → ℝ)
    (L P t : ℝ) (x : M) (f : ℝ → M → ℝ) : Prop where
  eq : f t x = w t x
  spatial : ∀ᶠ y in 𝓝 x, f t y ≤ w t y
  past : ∀ᶠ s in 𝓝[<] t, f s x ≤ w s x
  jet : ScalarJet S t x f (heat S t x f)
  slope : slopeSq (S.metric t) (f t) x ≤ 144
  upper : heat S t x f ≤ -(L/2)/clock t + (12*P+36)/clock t

variable {L B P : ℝ} {d : ℝ → M → ℝ}

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem near_support (S : SolutionFamily (I := I) (M := M)) (L : ℝ)
    (ht : t ≤ 0) (hp : 0 ≤ P) (hb : 0 < B)
    (hx : d t x < B) (hs : ∀ᶠ y in 𝓝 x, d t y < B)
    (hu : ∀ᶠ s in 𝓝[<] t, d s x < B) :
    ∃ f, Lower S (front L B d) L P t x f := by
  have eq (s y) (e : d s y < B) : L*clock s + 2*B + -B = front L B d s y := by
    rw [front,flat (show B⁻¹*d s y ≤ 1 by rw [inv_mul_eq_div,div_le_iff₀ hb]; linarith),mul_one]
  have j := (shift (constant S x t (-B)) (clock_deriv ht L B)).1
  refine ⟨fun s _ => L*clock s + 2*B + -B,eq t x hx,hs.mono (fun y h => (eq t y h).le),
    hu.mono (fun s h => (eq s x h).le),⟨j.reg,j.eqn.1,rfl⟩,?_,?_⟩
  · rw [slopeSq,gradientFun_const,map_zero]; norm_num
  · rw [j.eqn.2,add_zero]
    exact le_add_of_nonneg_right (div_nonneg (by positivity) (clock_pos ht).le)

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem far_support (ht : t ≤ 0) (hp : 0 ≤ P) (hb : clock t ≤ B)
    (hl : L*clock t ≤ B) (hx : B ≤ d t x) (hw : 0 < front L B d t x)
    (h : Raw S d 1 (P/clock t) t x f) :
    ∃ k, Lower S (front L B d) L P t x k := by
  have hd := clock_pos ht
  have b := hd.trans_le hb
  have hu : 1 ≤ B⁻¹*f t x := by rw [h.eq,inv_mul_eq_div,le_div_iff₀ b]; linarith
  have hh : profile (B⁻¹*f t x) ≤ 3 := by
    apply le_of_mul_le_mul_left _ b
    rw [h.eq]
    unfold front at hw
    linarith
  have j := scale h.jet B⁻¹
  have q : -(P/clock t) ≤ B * (B⁻¹ * heat S t x f) := by
    rw [mul_inv_cancel_left₀ b.ne']
    exact h.lower
  have z : slopeSq (S.metric t) (fun y => B⁻¹ * f t y) x ≤ (B⁻¹)^2 := by
    rw [slope_scale h.jet.reg]
    exact mul_le_of_le_one_right (sq_nonneg _) (by simpa using h.slope)
  obtain ⟨h₁,h₂⟩ := cost_bound hp hd hb hu hh q z
  obtain ⟨k,hs⟩ := shift (scale (quartic j) (-B)) (clock_deriv ht L B)
  have dom (s y) (e : d s y ≤ f s y) :
      L*clock s + 2*B + -B*(1+(B⁻¹*f s y-1)^4) ≤ front L B d s y := by
    exact add_le_add le_rfl (mul_le_mul_of_nonpos_left
      (dominates (mul_le_mul_of_nonneg_left e (by positivity))) (by linarith))
  refine ⟨fun s y => L*clock s + 2*B + -B*(1+(B⁻¹*f s y-1)^4),?_,h.spatial.mono (fun y e => dom t y e), h.past.mono (fun s e => dom s x e),
    ⟨k.reg,k.eqn.1,rfl⟩,?_,?_⟩
  · rw [front,← h.eq,high hu]
  · rw [hs,slope_scale (quartic j).reg,quartic_slope j]
    exact h₂
  · rw [k.eqn.2]
    exact add_le_add le_rfl h₁

end Propagation
end AncientKRF

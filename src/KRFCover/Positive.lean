import KRFCover.Synge
import KRFAdvanced.Ricci
import DifferentialGeometry.Geometry.Curvature.Algebraic.CurvatureOperatorCone

/-! # Curvature of complex lines in the positive Ricci factor
Nonnegative curvature operator is required here only for the compact
model. It is not imposed on the original flow.
-/

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

namespace AncientKRF.Cover
open Parallel
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner

def NonnegativeOperator (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ x, (⟨metricRm04At g x,metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩ :
    algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)

variable [CompleteSpace E] [BoundarylessManifold I M]

private theorem mixed_nonpos {A B C : ℝ} (ha : A ≤ 0)
    (hp : ∀ t : ℝ, 0 ≤ t*t*A + t*B + (t*B+C)) : B ≤ 0 := by
  by_contra! hb
  let t := (-C-1)/(2*B)
  have he : t * (2*B) = -C-1 := div_mul_cancel₀ _ (by positivity)
  linarith only [hp t,he,mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg t) ha]

private theorem two_lines (hk : IsKahler g J) (hc : NonnegativeOperator g)
    (x : M) (v w : TangentSpace I x) (t : ℝ) :
    0 ≤ t*t*bisec (paperRm g x) (J x) v v + t*bisec (paperRm g x) (J x) v w +
      (t*bisec (paperRm g x) (J x) v w + bisec (paperRm g x) (J x) w w) := by
  have a := hk.identities x
  have h := mem_algebraicCurvatureOperatorNonnegativeCone.mp (hc x) 2
    ![t,1] ![J x v,J x w] ![v,w]
  simp only [algebraicCurvatureOperatorQuadraticEval,Fin.sum_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one,mul_one,one_mul] at h
  have e (u z : TangentSpace I x) :
      metricRm04StandardAt g x (J x u) u z (J x z) = bisec (paperRm g x) (J x) u z := by
    exact (neg_inj.mp (a.skew (J x u) u z (J x z)))
  change 0 ≤ t*t*metricRm04StandardAt g x (J x v) v v (J x v) +
    t*metricRm04StandardAt g x (J x v) v w (J x w) +
      (t*metricRm04StandardAt g x (J x w) w v (J x v) +
        metricRm04StandardAt g x (J x w) w w (J x w)) at h
  rw [e,e,e,e,a.b_symm w v] at h
  exact h

/-- A null complex line of a nonnegative curvature operator lies in the Ricci kernel. -/
theorem positive_holomorphic (hk : IsKahler g J) (hc : NonnegativeOperator g)
    (hr : ∀ x (v : TangentSpace I x), v ≠ 0 → 0 < ricciTensor g x v v) :
    PositiveHolomorphic g J := by
  intro x v hv
  have a := hk.identities x
  have he : bisec (paperRm g x) (J x) v v =
      g.inner x (riemannOp (leviCivitaConnection g) x (J x v) v v) (J x v) := by
    unfold bisec
    rw [a.skew v (J x v),paperRm,neg_neg,eq_inner_riem,g.symm]
  rw [← he]
  by_contra! hzero
  let e := smoothOrthoFrameBasis g x
  have ho (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (e i) (e j) = if i = j then 1 else 0 := by
    have : NeZero (Module.finrank ℝ E) :=
      ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
    simp only [e,smoothOrthoFrameBasis_apply]
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  have hj (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (J x (e i)) (J x (e j)) = if i = j then 1 else 0 :=
    (hk.orthogonal x _ _).trans (ho i j)
  have hs := Finset.sum_nonpos (s := Finset.univ)
    (fun i _ => mixed_nonpos hzero (two_lines hk hc x v (e i)))
  simp_rw [a.b_sectional] at hs
  have hJ := sectional_trace g x v (J x ∘ e) hj
  simp only [Function.comp_apply] at hJ
  rw [Finset.sum_add_distrib,sectional_trace g x v e ho,hJ,
    metricRicciAt_apply_eq_ricciTensor] at hs
  linarith only [hr x v hv,hs]

end AncientKRF.Cover
end

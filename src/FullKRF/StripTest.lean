import FullKRF.FlatTest

/-! # Blowing down the lifted comparison detects the Euclidean dimension -/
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
universe u v
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false


namespace RealFactor
variable {k m j l : ℕ} (A : RealFactor.{u} k) (B : RealFactor.{v} j)

open FlatTest
variable {A B} {a : A.total m} {b : B.total l} {T L δ W : ℝ}

theorem StripPair.fits (U : StripPair A B a b (3*T) L)
    (hT : 0 < T) (hw : ∀ x y, B.d x y ≤ W) (ht : W ≤ T*δ)
    (hl : 0 ≤ L) (hu : L ≤ 2) (hd : L ≤ 1+δ) :
    Fits m l δ := by
  let z : V m → A.total m := fun x => (a.1,T • x + a.2)
  have hz : z 0 = a := by simp [z]
  have hdist (x y : V m) : A.D (z x) (z y) = T * dist x y := by
    rw [show A.D (z x) (z y) = dist (T • x + a.2) (T • y + a.2) from A.D_right _ _ _,
      dist_add_right,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hT.le,dist_eq_norm]
  have hnorm (x : V m) (hx : ‖x‖ ≤ 1) : A.D (z x) a ≤ T := by
    have h := hdist x 0
    rw [hz,dist_zero_right] at h
    rw [h]
    exact mul_le_of_le_one_right hT.le hx
  have hzin (x : V m) (hx : ‖x‖ ≤ 1) : dist (z x).2 a.2 < 3*T :=
    (A.snd_le _ _).trans_lt ((hnorm x hx).trans_lt (by linarith))
  have hin (x : V m) (hx : ‖x‖ ≤ 1) : dist (U.f (z x)).2 b.2 < 3*T := by
    have h := U.forward (z x) a (hzin x hx) (by rw [dist_self]; positivity)
    rw [U.fa] at h
    exact ((B.snd_le _ _).trans h).trans_lt
      ((mul_le_mul hu (hnorm x hx) (A.D_nonneg _ _) (by norm_num)).trans_lt (by linarith))
  let f : V m → V l := fun x => T⁻¹ • ((U.f (z x)).2 - b.2)
  have he (x y : V m) : dist (U.f (z x)).2 (U.f (z y)).2 = T * dist (f x) (f y) := by
    unfold f
    rw [dist_eq_norm,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ T⁻¹),mul_inv_cancel_left₀ hT.ne']
  refine ⟨f,by simp [f,hz,U.fa],?_⟩
  intro x y hx hy
  constructor
  · have h := (B.snd_le _ _).trans (U.forward _ _ (hzin x hx) (hzin y hy))
    rw [he,hdist,mul_left_comm L] at h
    exact (le_of_mul_le_mul_left h hT).trans (mul_le_mul_of_nonneg_right hd dist_nonneg)
  have h := U.backward _ _ (hin x hx) (hin y hy)
  rw [U.left _ (hzin x hx),U.left _ (hzin y hy),hdist] at h
  have h' : B.D (U.f (z x)) (U.f (z y)) ≤ T*(dist (f x) (f y)+δ) := by
    apply (B.D_le_add _ _).trans
    rw [he,mul_add,add_comm (T * dist _ _)]
    exact add_le_add ((hw _ _).trans ht) le_rfl
  apply le_of_mul_le_mul_left _ hT
  rw [mul_left_comm T (1+δ)]
  exact h.trans (mul_le_mul hd h' (B.D_nonneg _ _) (hl.trans hd))

end RealFactor

end Paper
end AncientKRF
end

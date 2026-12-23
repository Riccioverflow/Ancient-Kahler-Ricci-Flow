import FullKRF.StripPair
import FullKRF.FactorProduct

/-! # Control of the Euclidean components on the compact slice -/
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

variable {A B} {a : A.total m} {b : B.total l} {R L t δ W : ℝ}

namespace StripPair

/-- The compact slice through the marked point stays close to the
corresponding compact slice in the second cover. The extra test point
lies on the line through the two target Euclidean coordinates. -/
theorem offset (U : StripPair A B a b R L)
    (ht : 0 < t) (hδ : 0 < δ) (hw : 0 ≤ W)
    (ha : ∀ x y, A.d x y ≤ W)
    (hl : 0 ≤ L) (hl' : L ≤ 2) (hL : L^4*t ≤ t+1)
    (hs : 4*W^2 ≤ (t+1)*δ^2) (hr : 4*t*W < R)
    (x : A.X) : dist (U.f (x,a.2)).2 b.2 ≤ δ := by
  let X : A.total m := (x,a.2)
  let d := dist (U.f X).2 b.2
  have hn : 0 ≤ d := dist_nonneg
  have hp : 0 < R := lt_of_le_of_lt (by positivity) hr
  have hx : dist X.2 a.2 < R := by simpa [X] using hp
  have he : dist b.2 b.2 < R := by simpa using hp
  have hd : d ≤ 2*W := by
    have h := U.forward X a hx (by simpa using hp)
    rw [U.fa] at h
    refine ((B.snd_le _ _).trans h).trans ?_
    have heq : A.D X a = A.d x a.1 := A.D_left x a.1 a.2
    rw [heq]
    exact mul_le_mul hl' (ha _ _) (A.d_nonneg _ _) (by norm_num)
  let z : B.total l := (b.1,b.2 + t • (b.2 - (U.f X).2))
  obtain ⟨h₁,h₂⟩ := offset_ray (u := (U.f X).2) (v := b.2) ht
  change dist z.2 b.2 = t*d at h₁
  change dist (U.f X).2 z.2 = (t+1)*d at h₂
  have hz : dist z.2 b.2 < R := by
    rw [h₁]
    have hu := mul_le_mul_of_nonneg_left hd ht.le
    nlinarith only [hu,hr,mul_nonneg ht.le hw]
  have hv : dist (U.g z).2 a.2 ≤ L*(t*d) := by
    have h := U.backward z b hz he
    rw [U.gb,show B.D z b = dist z.2 b.2 from B.D_right b.1 _ _,h₁] at h
    exact (A.snd_le _ _).trans h
  have hu : dist (U.g z).2 a.2 < R := by
    apply hv.trans_lt
    calc
      L * (t * d) ≤ 2 * (t * (2 * W)) := by gcongr
      _ = 4*t*W := by ring
      _ < R := hr
  have hlow : (t+1)*d ≤ L*A.D X (U.g z) := by
    have h := U.forward X (U.g z) hx hu
    rw [U.right z hz] at h
    rw [← h₂]
    exact (B.snd_le _ _).trans h
  have hup : A.D X (U.g z)^2 ≤ W^2 + (L*(t*d))^2 := by
    apply (A.D_sq X (U.g z)).trans
    rw [dist_comm X.2]
    exact add_le_add (pow_le_pow_left₀ (A.d_nonneg _ _) (ha _ _) 2)
      (pow_le_pow_left₀ dist_nonneg hv 2)
  apply offset_algebra ht hδ hl hl' hL hs
  apply (pow_le_pow_left₀ (by positivity) hlow 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hup (sq_nonneg _)

end StripPair
end RealFactor

end Paper
end AncientKRF
end

import FullKRF.FactorDistance

/-! # Comparing products over large Euclidean balls -/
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

/-- Two lifts on product neighborhoods. Values outside the indicated strips
are irrelevant, which allows a common function type as the strips exhaust the covers. -/
structure StripPair (a : A.total m) (b : B.total l) (R L : ℝ) where
  f : A.total m → B.total l
  g : B.total l → A.total m
  fa : f a = b
  gb : g b = a
  forward : ∀ x y, dist x.2 a.2 < R → dist y.2 a.2 < R →
    B.D (f x) (f y) ≤ L * A.D x y
  backward : ∀ x y, dist x.2 b.2 < R → dist y.2 b.2 < R →
    A.D (g x) (g y) ≤ L * B.D x y
  left : ∀ x, dist x.2 a.2 < R → g (f x) = x
  right : ∀ y, dist y.2 b.2 < R → f (g y) = y

variable {A B} {a : A.total m} {b : B.total l} {R L t δ W : ℝ}

def StripPair.rev (U : StripPair A B a b R L) : StripPair B A b a R L :=
  ⟨U.g,U.f,U.gb,U.fa,U.backward,U.forward,U.right,U.left⟩

theorem offset_algebra {d : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hl : 0 ≤ L) (hl' : L ≤ 2) (hL : L ^ 4 * t ≤ t+1)
    (hs : 4*W^2 ≤ (t+1)*δ^2)
    (h : ((t+1)*d)^2 ≤ L^2*(W^2+(L*(t*d))^2)) : d ≤ δ := by
  apply le_of_sq_le_sq _ hδ.le
  apply le_of_mul_le_mul_left _ (show 0 < t+1 by positivity)
  have h₁ : L^2 * W^2 ≤ 4*W^2 := by
    have : L^2 ≤ 4 := by nlinarith
    gcongr
  have h₂ := mul_le_mul_of_nonneg_right hL (show 0 ≤ t*d^2 by positivity)
  linarith only [h,h₁,h₂,hs]

theorem offset_ray {u v : EuclideanSpace ℝ (Fin m)} (ht : 0 < t) :
    dist (v + t • (v-u)) v = t * dist u v ∧
    dist u (v + t • (v-u)) = (t+1)*dist u v := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le,
    dist_comm u v,dist_eq_norm v u,dist_comm u (v + t • (v-u)),dist_eq_norm,
    show v + t • (v-u) - u = (t+1) • (v-u) by rw [add_smul,one_smul]; abel,
    norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ t+1)]
  exact ⟨rfl,rfl⟩

end RealFactor

end Paper
end AncientKRF
end

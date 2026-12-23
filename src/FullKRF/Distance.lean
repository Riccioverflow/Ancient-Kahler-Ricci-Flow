import FullKRF.RealRicci
import FullKRF.TimeSum

/-! # The two simultaneous distance bounds in Lemma 2.9(i) -/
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
variable [ConnectedSpace M]

/-- The additive comparison on an arbitrary interval. It suffices to have
nonnegative complex sectional curvature and Type-I decay. -/
theorem WeakPIC2.distance_cost (h : WeakPIC2 F) (hn : 2 ≤ n) {C : ℝ} (hC : 0 < C)
    (hb : ∀ r ≤ (0:ℝ), ∀ x, rmNorm (F.S.metric r) x ≤ C / (1 + |r|))
    (hst : s ≤ t) (ht : t ≤ 0) (x y : M) :
    sliceDist F s x y - sliceDist F t x y ≤
      (10/3:ℝ) * ((n:ℝ)-1) * (2*Real.sqrt ((n:ℝ)*C)) * (Real.sqrt |s| - Real.sqrt |t|) := by
  apply telescope_cost (d := fun r => sliceDist F r x y) _ hst ht
  intro a b hab hb0 hlen
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hfac : 0 ≤ (10/3:ℝ) * ((n:ℝ)-1) := by linarith
  have h₁ := (h.distance_window hn hC hb hab hb0 x y).2
  rw [mul_assoc _ (Real.sqrt _) (b-a)] at h₁
  exact h₁.trans ((mul_le_mul_of_nonneg_left
    (short_sqrt_cost hab hb0 hlen (by positivity : 0 ≤ (n:ℝ)*C)) hfac).trans_eq (by ring))

/-- Lemma 2.9(i). The enlarged constant works simultaneously in (2.1)
and in the distance estimate including the terminal slice. -/
theorem lemma_2_9_i (h : RealKappa F κ) (hnf : Nonflat F) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hb : ∀ r ≤ (0:ℝ), ∀ x, rmNorm (F.S.metric r) x ≤ C₀ / (1 + |r|)) :
    ∃ C ≥ C₀, (∀ r ≤ (0:ℝ), ∀ x, rmNorm (F.S.metric r) x ≤ C / (1 + |r|)) ∧
      ∀ t₂ t₁ : ℝ, t₂ < t₁ → t₁ ≤ 0 → ∀ p q : M,
        sliceDist F t₂ p q - 8*((n:ℝ)-1)*C*(Real.sqrt |t₂| - Real.sqrt |t₁|) ≤
          sliceDist F t₁ p q ∧ sliceDist F t₁ p q ≤ sliceDist F t₂ p q := by
  let D := Real.sqrt ((n:ℝ)*C₀)
  let C := max C₀ D
  have hc : C₀ ≤ C := le_max_left _ _
  refine ⟨C,hc,fun r hr x => (hb r hr x).trans
    (div_le_div_of_nonneg_right hc (by positivity)),?_⟩
  intro a b hab hb0 x y
  have hn := hnf.two_le
  refine ⟨?_,sub_nonneg.mp (h.pic.distance_window hn hC₀ hb hab.le hb0 x y).1⟩
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hd : D ≤ C := le_max_right _ _
  have hd0 : 0 ≤ D := Real.sqrt_nonneg _
  have hl : (10/3:ℝ) * ((n:ℝ)-1) * (2*D) ≤ 8*((n:ℝ)-1)*C := by
    have hm := mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ (n:ℝ)-1)
    nlinarith [mul_nonneg (by linarith : 0 ≤ (n:ℝ)-1) hd0]
  have hs : 0 ≤ Real.sqrt |a| - Real.sqrt |b| := sub_nonneg.mpr
    (Real.sqrt_le_sqrt (by rw [abs_of_nonpos hb0,abs_of_nonpos (hab.le.trans hb0)]; linarith))
  exact sub_le_comm.mp ((h.pic.distance_cost hn hC₀ hb hab.le hb0 x y).trans
    (mul_le_mul_of_nonneg_right hl hs))

end Paper
end AncientKRF
end

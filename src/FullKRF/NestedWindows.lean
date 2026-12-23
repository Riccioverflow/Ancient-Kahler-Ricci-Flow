import FullKRF.CoreBalls
import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace

/-! # Nested large balls and control of the next compact slice -/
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
namespace Soul
variable [ConnectedSpace M]

/-- Large balls are nested and exhaust every compact set. The next
small ball is contained in the current ball with twice its radius. -/
theorem windows (h : RealKappa F κ) (hi : F.IsTypeI) (hn : Nonflat F) (p : M)
    (D : ℝ) :
    ∃ L : ℝ, 0 < L ∧ D ≤ L ∧ Monotone (windowBall F p L) ∧
      (∀ K : Set M, IsCompact K → ∀ᶠ i in atTop, K ⊆ windowBall F p L i) ∧
      ∀ (R : ℝ), 0 < R → ∀ i, windowBall F p R (i+1) ⊆ windowBall F p (2*R) i := by
  obtain ⟨A,hA,h₁,h₂⟩ := distances h hi hn
  let L := max A D + 1
  have hL : A+1 ≤ L := by unfold L; gcongr; exact le_max_left _ _
  refine ⟨L,by linarith,(le_max_right A D).trans (le_add_of_nonneg_right zero_le_one),?_,?_,?_⟩
  · intro i j hij x hx
    rcases hij.eq_or_lt with he|hlt
    · rwa [← he]
    rw [mem_window] at hx ⊢
    have hd : (i:ℝ) ≤ j := by exact_mod_cast hlt.le
    have ha := mul_le_mul_of_nonneg_right (show A ≤ L by linarith) (sub_nonneg.mpr hd)
    linarith only [(h₂ i j hlt p x).2,hx,ha]
  · intro K hK
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
    let : T3Space M := inferInstance
    let := inducedMetricSpace (F.S.metric 0)
    obtain ⟨r,hr⟩ := hK.isBounded.subset_closedBall p
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)] with i hi
    intro x hx
    have hb : sliceDist F 0 p x ≤ r := by
      change dist p x ≤ r
      rw [dist_comm]
      exact hr hx
    rw [mem_window]
    have ha := mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ (i:ℝ)+1)
    change r ≤ (i:ℝ) at hi
    linarith only [h₁ i p x,hb,ha,hi]
  intro R hR i x hx
  rw [mem_window] at hx ⊢
  rw [Nat.cast_add,Nat.cast_one] at hx
  have he := (h₂ i (i+1) (Nat.lt_succ_self _) p x).1
  linarith only [he,hx,mul_nonneg hR.le (Nat.cast_nonneg (α := ℝ) i)]

end Soul

end Paper
end AncientKRF
end

import FullKRF.CoreMaps
import FullKRF.Distance

/-! # The rescaled balls and the two distance estimates of Lemma 2.9(i) -/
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

/-- Squares of consecutive positive integers suffice. The ratio of
successive length scales is at most two. -/
def clock (i : ℕ) : ℝ := ((i:ℝ)+1)^2

theorem clock_pos (i : ℕ) : 0 < clock i := by unfold clock; positivity
theorem clock_mono : StrictMono clock := by
  intro i j hij
  unfold clock
  gcongr

theorem clock_large : Tendsto clock atTop atTop := by
  refine tendsto_atTop_mono (f := fun i : ℕ => (i:ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro i
  unfold clock
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

def windowBall (F : AncientFlow (𝓡 n) M) (p : M) (R : ℝ) (i : ℕ) :=
  ballAt F p (clock_pos i) R

variable {p x : M} {R S : ℝ} {i j : ℕ}

theorem ball_mono (hr : R ≤ S) : windowBall F p R i ⊆ windowBall F p S i :=
  fun _ hx => lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal hr)

theorem window_compact [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] (F : AncientFlow (𝓡 n) M) (p : M) (R : ℝ) (i : ℕ) :
    IsCompact (closure (windowBall F p R i)) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have h := (Reduced.slice_complete F (le_refl 0) (clock_pos i)).closedEBall_isCompact p R
  exact h.of_isClosed_subset isClosed_closure
    (closure_minimal (fun _ hx => (show riemannianEDistOf (Reduced.slice F 0 (clock_pos i)) p _ < ENNReal.ofReal R from hx).le) h.isClosed)

variable [ConnectedSpace M]

theorem mem_window :
    x ∈ windowBall F p R i ↔ sliceDist F (-(clock i)) p x < R*((i:ℝ)+1) := by
  change riemannianEDistOf (Reduced.slice F 0 (clock_pos i)) p x < ENNReal.ofReal R ↔ _
  rw [ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _),Reduced.slice_radius,
    zero_sub,show Real.sqrt (clock i) = (i:ℝ)+1 by
      rw [clock,Real.sqrt_sq (by positivity)],div_lt_iff₀ (by positivity)]
  rfl

theorem distances (h : RealKappa F κ) (hi : F.IsTypeI) (hn : Nonflat F) :
    ∃ A : ℝ, 0 ≤ A ∧
      (∀ (i : ℕ) (p x : M),
        sliceDist F (-(clock i)) p x ≤ sliceDist F 0 p x + A*((i:ℝ)+1)) ∧
      (∀ (i j : ℕ), i < j → ∀ p x,
        sliceDist F (-(clock i)) p x ≤ sliceDist F (-(clock j)) p x ∧
        sliceDist F (-(clock j)) p x ≤ sliceDist F (-(clock i)) p x + A*((j:ℝ)-i)) := by
  obtain ⟨C,hC,hb⟩ := hi
  obtain ⟨D,hD,_,he⟩ := lemma_2_9_i h hn hC hb
  have h₀ : (1:ℝ) ≤ n := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hn.two_le)
  have hd := hC.trans_le hD
  have hs (i : ℕ) : Real.sqrt |-(clock i)| = (i:ℝ)+1 := by
    rw [abs_neg,abs_of_pos (clock_pos i),clock,Real.sqrt_sq (by positivity)]
  refine ⟨8*((n:ℝ)-1)*D,mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h₀)) hd.le,?_,?_⟩
  · intro i p x
    have ht := (he _ _ (neg_lt_zero.mpr (clock_pos i)) le_rfl p x).1
    rw [hs,abs_zero,Real.sqrt_zero,sub_zero] at ht
    linarith only [ht]
  intro i j hij p x
  obtain ⟨h₁,h₂⟩ := he _ _ (neg_lt_neg (clock_mono hij)) (neg_neg_of_pos (clock_pos i)).le p x
  rw [hs,hs,add_sub_add_right_eq_sub] at h₁
  exact ⟨h₂,by linarith only [h₁]⟩

end Soul

end Paper
end AncientKRF
end

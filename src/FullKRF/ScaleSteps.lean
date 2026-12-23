import FullKRF.ScaleTime

/-! # Square-root growth of the logarithmic distortion for a tested ball -/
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
/-- Split the interval at t−Br² and t−r². The first two steps
use the global bound. Only the last one needs the scalar test. -/
theorem typeI_long_step [ConnectedSpace M] (hd : 0 < n) (h : RealPropagation.Nonneg F)
    (hi : F.IsTypeI) :
    ∃ D > (0:ℝ), ∀ B : ℝ, 1 ≤ B → ∀ t ≤ 0, ∀ r > (0:ℝ), ∀ x,
      F.S.scalar t x ≤ 1/r^2 → ∀ v : TangentSpace (𝓡 n) x,
      (F.S.metric (t-B^2*r^2)).inner x v v ≤
      Real.exp (D*B) * (F.S.metric t).inner x v v := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : T3Space M := inferInstance
  let : T2Space (TangentBundle (𝓡 n) M) := inferInstance
  obtain ⟨K,hK,h₁⟩ := typeI_metric_steps hi
  obtain ⟨L,hL,h₂⟩ := ScalarSpread.metric_bound h hi
  let H := K + L
  have hH : 0 < H := by unfold H; positivity
  refine ⟨3*H,by positivity,fun B hB t ht r hr x hx v => ?_⟩
  have hp := zero_lt_one.trans_le hB
  have hh := le_mul_of_one_le_right hH.le hB
  have hc : K*B ≤ H*B := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL.le) hp.le
  let Q := Real.exp (H*B)
  let u (s : ℝ) := (F.S.metric s).inner x v v
  have step (a b : ℝ) (ha : a ≤ b) (hb : b ≤ 0) (hs : b-a ≤ B*(1-b)) :
      u a ≤ Q*u b :=
    (h₁ B hB a b ha hb hs x v).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hc) (metric_inner_self_nonneg _ _ _))
  have h₃ : u (t-r^2) ≤ Q*u t := by
    rcases le_total (1-t) (r^2) with hs|hs
    · have hQ : L ≤ Q := by
        unfold Q
        have he := Real.add_one_le_exp (H*B)
        unfold H at hh he
        linarith
      exact (h₂ t ht r hr hs x hx v).trans (mul_le_mul_of_nonneg_right hQ
        (metric_inner_self_nonneg _ _ _))
    apply step _ _ (sub_le_self _ (sq_nonneg _)) ht
    rw [sub_sub_cancel]
    exact hs.trans (le_mul_of_one_le_left (by linarith) hB)
  have hbr := le_mul_of_one_le_left (sq_nonneg r) hB
  have hs := sub_le_self t (sq_nonneg r)
  have h₄ : u (t-B*r^2) ≤ Q*u (t-r^2) := by
    apply step _ _ (sub_le_sub_left hbr _) (hs.trans ht)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le ht]
  have h₅ : u (t-B^2*r^2) ≤ Q*u (t-B*r^2) := by
    have hbb := mul_le_mul_of_nonneg_right (show B ≤ B^2 by nlinarith) (sq_nonneg r)
    apply step _ _ (sub_le_sub_left hbb _) (by linarith)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le ht]
  have hq : 0 < Q := Real.exp_pos _
  refine h₅.trans ((mul_le_mul_of_nonneg_left (h₄.trans
    (mul_le_mul_of_nonneg_left h₃ hq.le)) hq.le).trans_eq ?_)
  rw [show 3*H*B = H*B + (H*B + H*B) by ring,Real.exp_add,Real.exp_add]
  simp only [Q,u,mul_assoc]

end Paper
end AncientKRF
end

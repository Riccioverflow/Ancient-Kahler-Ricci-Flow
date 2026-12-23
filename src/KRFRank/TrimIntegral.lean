import KRFRank.TestMoment

/-! # Vanishing contribution from cutting off at an endpoint -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable [ConnectedSpace M]


open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
open MeasureTheory EntropyRigidity
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure (𝓡 n) M

variable [CompactSpace M] {m d e : ℕ} {p q : M} {r : ℝ}


omit [ConnectedSpace M]
variable {σ a b : ℝ} {k l : ℕ}


theorem EndEstimate.trim_integral (h : EndEstimate G f σ a r d) (b : ℝ)
    (k l m : ℕ) (hk : m+1 ≤ k+d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε ∈ Ioc (0:ℝ) 1,
      testMoment G f m (endTrim σ a b k l ε) ≤ B * ε := by
  obtain ⟨C,hC,h₁⟩ := h.volume
  obtain ⟨D,hD,h₂⟩ := endTrim_bound a b k l m h.sign
  refine ⟨C*D,mul_nonneg hC hD,fun ε hε => ?_⟩
  let S := {x | σ * (f x - a) ≤ ε}
  have hs : MeasurableSet S :=
    (isClosed_le (continuous_const.mul (f.contMDiff.continuous.sub continuous_const))
      continuous_const).measurableSet
  have hi : Integrable (S.indicator (fun _ => ε^k*D) : M → ℝ) (μg G) :=
    (int_of_cont G (continuous_const (y := ε^k*D))).indicator hs
  have hj := (test_integrable G f m (endTrim_smooth σ a b k l ε)).const_mul (ε^m)
  have hl := integral_mono hj hi (fun x => by
    by_cases hm : x ∈ S
    · rw [Set.indicator_of_mem hm]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg hε.1.le m)).trans
        (h₂ ε hε _ ⟨h.range x,hm⟩)
    have hx : ε < σ*(f x-a) := lt_of_not_ge hm
    rw [Set.indicator_of_notMem hm,endTrim_vanish k l m hε.1 hx,mul_zero])
  rw [integral_const_mul,integral_indicator_const _ hs,smul_eq_mul] at hl
  apply le_of_mul_le_mul_left _ (pow_pos hε.1 m)
  refine hl.trans ?_
  calc
    _ ≤ C * ε^d * (ε^k*D) :=
      mul_le_mul_of_nonneg_right (h₁ ε hε.1) (mul_nonneg (pow_nonneg hε.1.le _) hD)
    _ = C * D * ε^(k+d) := by rw [pow_add]; ring
    _ ≤ C * D * ε^(m+1) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hε.1.le hε.2 hk) (mul_nonneg hC hD)
    _ = ε^m * (C*D*ε) := by rw [pow_succ]; ring

end Soliton
end AncientKRF
end

import FullKRF.HighCanonical
import FullKRF.ShrinkOrder

/-! # Theorem 3.15. Canonical parabolic neighborhoods on the closed late time interval -/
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
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Metric.Family
variable {S : SolutionFamily (I := 𝓡 n) (M := M)} {i m : ℕ} {Q C ε : ℝ}

omit [T2Space M] [SigmaCompactSpace M] in
theorem canonical_ball (S : SolutionFamily (I := 𝓡 n) (M := M))
    (t : ℝ) (x : M) {r : ℝ} (hr : 0 < r) (hq : 0 < 1/r^2) (a : ℝ) :
    riemannianBallOf ((parabolicSolution S t (1/r^2) hq).metric 0) x a =
      riemannianBallOf (S.metric t) x (a*r) := by
  rw [parabolicSolution_metric_apply_zero]
  have hh := riemannianBallOf_scaleMetric _ hq (S.metric t) x (a*r)
  rw [Real.sqrt_div zero_le_one,Real.sqrt_one,Real.sqrt_sq hr.le,
    show 1/r * (a*r) = a by field_simp] at hh
  exact hh

variable [ConnectedSpace M] [NoncompactSpace M]

/-- The scale is chosen before the point and the time. The explicit ball
and time identities specify the unscaled cylinder from the statement.
ParabolicChart.mixed_derivatives gives the pullback estimate for every
pair of spatial and temporal orders up to the integer part of ε⁻¹. -/
theorem theorem_3_15 (hd : n = 2*m)
    (S : SolutionFamily (I := 𝓡 n) (M := M)) (J : TangentJ (𝓡 n) M)
    (hs : IsSolutionOn S (RealTimeInterval.closed 0 2 (by norm_num)))
    (hc : ∀ t ∈ Icc (0:ℝ) 2, RiemannianMetricComplete (S.metric t))
    (hk : ∀ t ∈ Icc (0:ℝ) 2, IsKahler (S.metric t) J)
    (hb : ∀ t ∈ Icc (0:ℝ) 2, ∀ x, BKAt (S.metric t) J x)
    (hn : ∀ t ∈ Icc (0:ℝ) 2, SliceNoncollapsed (S.metric t) κ)
    (he : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ t ∈ Icc (1:ℝ) 2, ∀ (x : M) (r : ℝ), 0 < r →
      S.scalar t x = 1/r^2 → 1/r₀^2 ≤ 1/r^2 →
      ∃ hq : 0 < 1/r^2,
        0 ≤ t - ε⁻¹*r^2 ∧ parabolicTime t (1/r^2) (-ε⁻¹) = t - ε⁻¹*r^2 ∧
        riemannianBallOf ((parabolicSolution S t _ hq).metric 0) x ε⁻¹ =
          riemannianBallOf (S.metric t) x (ε⁻¹*r) ∧
        Nonempty (ParabolicChart (parabolicSolution S t _ hq) J x κ ε⁻¹ ε ⌊ε⁻¹⌋₊) := by
  let : NeZero n := ⟨by
    intro hz
    let : Subsingleton M := singleton_of_dim_zero hz
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace M)) inferInstance⟩
  have h : FiniteKahler S J κ := ⟨hs,hc,hk,hb,hn⟩
  obtain ⟨A,hA,hc'⟩ := FiniteKahler.high_canonical.{u} hd h.positive (inv_pos.mpr he) he ⌊ε⁻¹⌋₊
  have hroot : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  refine ⟨1/Real.sqrt A,by positivity,?_⟩
  intro t ht x r hr hx hl
  rw [div_pow,one_pow,Real.sq_sqrt hA.le,one_div,one_div,inv_inv] at hl
  have hq : (0:ℝ) < 1/r^2 := by positivity
  obtain ⟨ht',hp⟩ := hc' M S J h t ht x _ hq hx hl
  have heq : ε⁻¹/(1/r^2) = ε⁻¹*r^2 := by rw [div_div_eq_mul_div,div_one]
  rw [heq] at ht'
  refine ⟨hq,ht',?_,canonical_ball S t x hr hq _,hp⟩
  unfold parabolicTime
  rw [neg_div,heq,sub_eq_add_neg]

end Paper
end AncientKRF
end

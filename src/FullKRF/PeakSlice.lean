import FullKRF.ChartIndex
import FullKRF.SlabSample
import FullKRF.Paper313

/-! # Uniform lower bound throughout a near-maximal time slice -/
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

namespace FiniteKahler

variable [NeZero n]

omit [NeZero n] in
theorem near_model [ConnectedSpace M] [NoncompactSpace M] (h : FiniteKahler S J κ)
    (hi : ∀ P : FiniteSample.{u} n κ 4 i, NoncompactSpace P.X →
      P.rescaled.scalar 0 P.p = 1 → NearModel (P.rescaled.metric 0) P.J P.p m κ ε)
    (ht : t ∈ Icc (1/2:ℝ) 2) (x : M) (hp : 0 < S.scalar t x)
    (hl : 4*((i:ℝ)+2) ≤ S.scalar t x)
    (hu : ∀ r ∈ Icc (1/4:ℝ) t, ∀ y, S.scalar r y ≤ 4 * S.scalar t x) :
    NearModel (scaleMetric (S.scalar t x) hp (S.metric t)) J x m κ ε := by
  let P := h.controlled x ht hp hl hu
  have hv : P.rescaled.scalar 0 P.p = 1 := by
    change (parabolicSolution S t _ hp).scalar 0 x = 1
    rw [parabolicSolution_scalar]
    change (S.scalar t x)⁻¹ * S.scalar (t+0/S.scalar t x) x = 1
    rw [zero_div,add_zero,inv_mul_cancel₀ hp.ne']
  have hm : NearModel ((parabolicSolution S t _ hp).metric 0) J x m κ ε :=
    hi P (show NoncompactSpace M from inferInstance) hv
  rwa [parabolicSolution_metric_apply_zero] at hm

theorem slice_lower (hd : n = 2*m) (hκ : 0 < κ) :
    ∃ A : ℝ, 0 < A ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [NoncompactSpace M]
      (S : SolutionFamily (I := 𝓡 n) (M := M)) (J : TangentJ (𝓡 n) M),
      FiniteKahler S J κ → ∀ t ∈ Icc (1/2:ℝ) 2, ∀ x, A ≤ S.scalar t x →
        (∀ r ∈ Icc (1/4:ℝ) t, ∀ y, S.scalar r y ≤ 2 * S.scalar t x) →
          ∀ y, 3 * S.scalar t x ≤ 4 * S.scalar t y := by
  obtain ⟨η,hη,hs⟩ := theorem_3_13.{u} (m := m) hκ (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨j,hj⟩ := chart_index.{u} hd κ hη
  refine ⟨8*((j:ℝ)+2),by positivity,?_⟩
  intro X _ _ _ _ _ _ _ U K h a ha x hx hu
  let q := U.scalar a x/2
  have hp : 0 < U.scalar a x := lt_of_lt_of_le (by positivity) hx
  have hq : 0 < q := half_pos hp
  have hl : 4*((j:ℝ)+2) ≤ q := by unfold q; linarith
  let g := scaleMetric q hq (U.metric a)
  have he (z : X) : metricScalarAt g z = U.scalar a z / q := by
    unfold g
    rw [scalar_scale,div_eq_inv_mul]
    rfl
  have hm : HighModels g K m κ 1 η := by
    intro z hz
    rw [he] at hz
    have hz' : q ≤ U.scalar a z := (one_le_div hq).mp hz
    exact NearModel.chart hq (hq.trans_le hz') (h.near_model hj ha z (hq.trans_le hz')
      (hl.trans hz') (fun r hr y => (hu r hr y).trans (by unfold q at hz'; linarith)))
  have ha' : a ∈ Icc (0:ℝ) 2 := ⟨by linarith [ha.1],ha.2⟩
  have hx' : metricScalarAt g x = 2 := by
    rw [he,div_eq_iff hq.ne']
    unfold q
    ring
  intro y
  have hh := hs n hd X g K ((h.complete a ha').scaleMetric _ hq)
    ((h.kahler a ha').scale hq) hm x hx'.ge y
  rw [hx',he] at hh
  have h₁ : (3/2:ℝ) ≤ U.scalar a y / q := by linarith [(abs_le.mp hh).1]
  have h₂ := (le_div_iff₀ hq).mp h₁
  unfold q at h₂
  linarith

end FiniteKahler
end Paper
end AncientKRF
end

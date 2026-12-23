import FullKRF.PeakBound
import FullKRF.WindowCanonical

/-! # Uniform canonical neighborhoods at arbitrary sufficiently high late points -/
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

/-- Threshold before the flow, for a prescribed common spatial and
temporal radius, an error tolerance, and any number of derivatives. -/
theorem high_canonical [NeZero n] (hd : n = 2*m) (hκ : 0 < κ)
    {R : ℝ} (hR : 0 < R) (he : 0 < ε) (p : ℕ) :
    ∃ A : ℝ, 0 < A ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [NoncompactSpace M]
      (S : SolutionFamily (I := 𝓡 n) (M := M)) (J : TangentJ (𝓡 n) M),
      FiniteKahler S J κ → ∀ t ∈ Icc (1:ℝ) 2, ∀ x, ∀ Q : ℝ, ∀ hq : 0 < Q,
        S.scalar t x = Q → A ≤ Q → 0 ≤ t - R/Q ∧
          Nonempty (ParabolicChart (parabolicSolution S t Q hq) J x κ R ε p) := by
  obtain ⟨B,hB,hh⟩ := before_terminal.{u} hd hκ
  obtain ⟨j,hj⟩ := canonical_index.{u} n κ hR he p
  refine ⟨max B (max R (4*((j:ℝ)+2))),hB.trans_le (le_max_left _ _),?_⟩
  intro X _ _ _ _ _ _ _ U K h a ha x q hq hx hlarge
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hlarge
  obtain ⟨hb,hl⟩ := max_le_iff.mp h₂
  have hu (r : ℝ) (hr : r ∈ Icc (1/4:ℝ) a) (y : X) : U.scalar r y ≤ 4 * q := by
    have hw := h.to_terminal ha x (fun v hv => hh X U K h v hv x) hr y
    rw [hx] at hw
    exact hw.trans (max_le (by linarith) le_rfl)
  let P := h.controlled x (t := a) ⟨by linarith [ha.1],ha.2⟩ hq hl hu
  have hv : P.rescaled.scalar 0 P.p = 1 := by
    change (parabolicSolution U a q hq).scalar 0 x = 1
    rw [parabolicSolution_scalar]
    change q⁻¹ * U.scalar (a+0/q) x = 1
    rw [zero_div,add_zero,hx,inv_mul_cancel₀ hq.ne']
  exact ⟨sub_nonneg.mpr ((div_le_one_of_le₀ hb hq.le).trans ha.1),
    hj P (show NoncompactSpace X from inferInstance) hv⟩

end FiniteKahler
end Paper
end AncientKRF
end

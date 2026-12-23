import FullKRF.AffineScalar
import FullKRF.ModelSolution

/-! # The terminal scalar derivative of a normalized Kähler model -/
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

variable {m : ℕ}

/-- The lower bound for the normalized scalar derivative in the proof
of Theorem 3.15. At the terminal time only a left derivative is asserted. -/
theorem KahlerPresentation.scalar_rate_one (P : KahlerPresentation F J m)
    (x : M) (hx : F.S.scalar 0 x = 1) (hm : 0 < m) :
    ∃ d, HasDerivWithinAt (fun t => F.S.scalar t x) d (Iic 0) 0 ∧ 1/(m:ℝ) ≤ d := by
  obtain ⟨d,hd,h⟩ := P.affine.terminal_rate x
  rw [hx,P.dim,Nat.cast_mul,Nat.cast_ofNat] at h
  refine ⟨d,hd,(div_le_iff₀ (by exact_mod_cast hm : (0:ℝ) < m)).mpr ?_⟩
  linarith only [h]

theorem InKahlerModels.terminal_rate (h : InKahlerModels G J m κ) :
    ∃ F : AncientFlow (𝓡 n) M, F.S.metric 0 = G ∧ F.KappaSolution J κ ∧
      Nonempty (KahlerPresentation F J m) ∧
      ∀ x : M, ∃ d, HasDerivWithinAt (fun t => F.S.scalar t x) d (Iic 0) 0 ∧
        1/(m:ℝ) ≤ d := by
  obtain ⟨F,hg,hf,⟨P⟩⟩ := h.solution
  refine ⟨F,hg,hf,⟨P⟩,fun x => P.scalar_rate_one x ?_ (lt_of_lt_of_le (by decide) h.min_dim)⟩
  change metricScalarAt (F.S.metric 0) x = _
  rw [hg,h.1]

end Paper
end AncientKRF
end

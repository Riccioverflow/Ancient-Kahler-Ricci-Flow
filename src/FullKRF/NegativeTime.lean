import KRFRank.Paper33
import KRFRank.PastTrace
import KRFRank.ScalarRank

/-! # The unbounded-curvature input of the revised Theorem 1.1 and shifts to earlier times -/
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


/-- The hypotheses of revised Theorem 1.1, before obtaining curvature bounds. -/
structure KahlerData (F : AncientFlow (𝓡 n) M) (J : TangentJ (𝓡 n) M) (κ : ℝ) : Prop where
  kahler : F.Kahler J
  bk : F.HasBK J
  nc : F.Noncollapsed κ

/-- Uniform bounds strictly before the final slice. The constants may diverge at zero. -/
def PastBounds (F : AncientFlow (𝓡 n) M) : Prop :=
  ∀ b : ℝ, b < 0 → ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≤ b, ∀ x, rmNorm (F.S.metric t) x ≤ B

def earlier (F : AncientFlow (𝓡 n) M) (hb : b < 0) : AncientFlow (𝓡 n) M where
  S := ⟨fun t => F.S.metric (b + t)⟩
  complete t ht := F.complete (b+t) (add_nonpos hb.le ht)
  smooth := by
    have h : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t => b + t) :=
      contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id)
    exact ContMDiffOn.comp F.smooth
      ((h.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      (fun _ hy => ⟨add_nonpos hb.le hy.1,mem_univ _⟩)
  equation t ht x v w := by
    have h₁ := (F.equation (b+t) (add_nonpos hb.le ht) x v w).hasDerivAt
      (Iic_mem_nhds (add_neg_of_neg_of_nonpos hb ht))
    have h₂ := h₁.comp t ((hasDerivAt_id' t).const_add b)
    rw [mul_one] at h₂
    exact h₂.hasDerivWithinAt

theorem KahlerData.earlier_solution (h : KahlerData F J κ) (hp : PastBounds F)
    (hb : b < 0) : (earlier F hb).KappaSolution J κ := by
  obtain ⟨B,hB,hbound⟩ := hp b hb
  exact ⟨fun t ht => h.kahler _ (add_nonpos hb.le ht),
    fun t ht => h.bk _ (add_nonpos hb.le ht),
    ⟨B,hB,fun t ht => hbound (b+t) (add_le_of_nonpos_right ht)⟩,
    fun t ht => h.nc _ (add_nonpos hb.le ht)⟩

variable [ConnectedSpace M]

theorem KahlerData.scalar_equal_before (h : KahlerData F J κ) (hp : PastBounds F)
    (ht : t < 0) (x y : M) : F.S.scalar t x = F.S.scalar t y := by
  have hh := (h.earlier_solution hp ht).theorem_3_3.scalar_constant le_rfl x y
  change F.S.scalar (t+0) x = F.S.scalar (t+0) y at hh
  simpa using hh


end Paper
end AncientKRF
end

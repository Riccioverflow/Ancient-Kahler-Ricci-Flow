import FullKRF.InteriorBound

/-! # Selecting a point close to the supremum over a complete time slab -/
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
variable [NeZero n] [ConnectedSpace M]

theorem near_maximum (h : FiniteKahler S J κ) (ht : t < 2)
    (hc : 0 < C) (hr : s ∈ Icc (1/4:ℝ) t) (y : M) (hy : C < S.scalar s y) :
    ∃ a ∈ Icc (1/4:ℝ) t, ∃ x, C < S.scalar a x ∧
      ∀ b ∈ Icc (1/4:ℝ) t, ∀ z, S.scalar b z ≤ 2 * S.scalar a x := by
  let U : Set ℝ := {q | ∃ a ∈ Icc (1/4:ℝ) t, ∃ x, S.scalar a x = q}
  obtain ⟨D,hD⟩ := h.past_bound ht
  have hU : BddAbove U := by
    refine ⟨D,?_⟩
    rintro _ ⟨a,ha,x,rfl⟩
    exact hD a ha x
  have hm : S.scalar s y ∈ U := ⟨s,hr,y,rfl⟩
  have hl := hy.trans_le (le_csSup hU hm)
  have hw : ∃ q ∈ U, max C (sSup U / 2) < q := by
    by_contra! hh
    have hu := csSup_le (show U.Nonempty from ⟨_,hm⟩) hh
    exact (max_lt hl (by linarith : sSup U/2 < sSup U)).not_ge hu
  obtain ⟨q,⟨a,ha,x,rfl⟩,h₁⟩ := hw
  refine ⟨a,ha,x,(max_lt_iff.mp h₁).1,?_⟩
  intro b hb z
  have h₂ := le_csSup hU (show S.scalar b z ∈ U from ⟨b,hb,z,rfl⟩)
  linarith [(max_lt_iff.mp h₁).2]

end FiniteKahler
end Paper
end AncientKRF
end

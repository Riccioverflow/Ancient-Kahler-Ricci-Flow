import FullKRF.ComparisonLift

/-! # The uniform injection of local groups in Remark 2.14 -/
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
universe u v
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    {P : RealPresentation G} {Q : RealPresentation H}
    {x : M} {y : N} {p : P.V} {q : Q.V} {ε r s : ℝ}
    {C : PointedComparison G x H y ε}


def PointedComparison.reverse (C : PointedComparison G x H y ε) :
    PointedComparison H y G x ε where
  positive := C.positive
  U := C.V
  V := C.U
  source_inner := C.target_inner
  target_inner := C.source_inner
  source_outer := C.target_outer
  target_outer := C.source_outer
  source_point := C.target_point
  φ := C.φ.symm
  pointed := by
    have he : (⟨y,C.target_point⟩ : C.V) = C.φ ⟨x,C.source_point⟩ :=
      Subtype.ext C.pointed.symm
    rw [he,C.φ.symm_apply_apply]

theorem comparison_charts_reverse (he : ∀ z : C.U, C.errorSq z ≤ ε^2)
    (hε : (n:ℝ) * ε ≤ 1/2) (hd : 2 ≤ n)
    (hr : (n:ℝ)^10 ≤ r) (hrs : r ≤ s) (hs : 300*s ≤ ε⁻¹ - ε)
    (hx : y ∈ Q.chart q r) (hy : x ∈ P.chart p s) :
    ChartWindow C.reverse (Q.chart q r) (P.chart p (100*s)) := by
  have hp : 0 ≤ r := (by positivity : 0 ≤ (n:ℝ)^10).trans hr
  have h₁ : 3*r ≤ ε⁻¹ - ε := by linarith
  have h₂ : 3*(100*s) ≤ ε⁻¹ - ε := by linarith
  have h₃ : 2*(3*r) ≤ 99*s := by linarith
  have h₄ : s ≤ 100*s := by linarith
  have hU := Q.chart_small hr hd hx
  have hV := P.chart_small (hr.trans (hrs.trans h₄)) hd (P.chart_mono p h₄ hy)
  refine ⟨?_,?_,?_⟩
  · intro w hw
    exact C.reverse.source_inner (lt_of_lt_of_le (hU hw) (ENNReal.ofReal_le_ofReal h₁))
  · intro w hw
    exact C.reverse.target_inner (lt_of_lt_of_le (hV hw) (ENNReal.ofReal_le_ofReal h₂))
  intro z hz
  apply P.chart_large hy
  have hf := C.inverse_ball he (by rwa [finrank_euclideanSpace_fin]) h₁ z (hU hz)
  exact lt_of_lt_of_le hf (ENNReal.ofReal_le_ofReal h₃)

variable [SigmaCompactSpace M]

/-- Remark 2.14 in the order of the printed proof. The homomorphism
is induced by a lift of the given comparison map. -/
theorem remark_2_14 (h : InRealModuli G κ) (he : ∀ z : C.U, C.errorSq z ≤ ε^2)
    (hε : ε ≤ chartTolerance n κ)
    (hp : P.FundamentalChart p r) (hq : Q.FundamentalChart q s)
    (hx : x ∈ P.chart p r) (hy : y ∈ Q.chart q s)
    (hr : (n:ℝ)^10 ≤ r) (hrs : r ≤ s)
    (hs : s ≤ (chartScale n κ)⁻¹ * (n:ℝ)^10) :
    Nonempty (ChartLift C P Q p q r s) := by
  obtain ⟨h₁,h₂⟩ := chartTolerance_bounds hε C.positive hs
  exact (comparison_charts he h₁ h.two_le hr hrs h₂ hx hy).lift hp hq

theorem remark_2_14_both (h : InRealModuli G κ) (he : ∀ z : C.U, C.errorSq z ≤ ε^2)
    (hε : ε ≤ chartTolerance n κ)
    (hp : P.FundamentalChart p r) (hq : Q.FundamentalChart q s)
    (hx : x ∈ P.chart p r) (hy : y ∈ Q.chart q s)
    (hr : r ∈ Icc ((n:ℝ)^10) ((chartScale n κ)⁻¹ * (n:ℝ)^10))
    (hs : s ∈ Icc ((n:ℝ)^10) ((chartScale n κ)⁻¹ * (n:ℝ)^10)) :
    (r ≤ s ∧ Nonempty (ChartLift C P Q p q r s)) ∨
      (s < r ∧ Nonempty (ChartLift C.reverse Q P q p s r)) := by
  rcases le_or_gt r s with hle | hlt
  · exact Or.inl ⟨hle,remark_2_14 h he hε hp hq hx hy hr.1 hle hs.2⟩
  obtain ⟨h₁,h₂⟩ := chartTolerance_bounds hε C.positive hr.2
  exact Or.inr ⟨hlt,(comparison_charts_reverse he h₁ h.two_le hs.1 hlt.le h₂ hy hx).lift hq hp⟩

end Paper
end AncientKRF
end

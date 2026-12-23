import FullKRF.LeafPeriods

/-! # A unit neighborhood of every selected leaf remains in the chart -/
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

open DifferentialGeometry.Topology
variable {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    {x : M} {y : N} {ε a R S : ℝ} {m : ℕ} {A B : LeafProduct H}


variable {K : TangentJ (𝓡 n) N} 
omit [SigmaCompactSpace M]
open FormPower
variable {l : ℕ} {L : TangentJ (𝓡 B.d) B.X}


omit [T2Space M] [T2Space N]

theorem unit_margin (he : 0 < ε) (hs : ε ≤ tubeThreshold m a) :
    ε⁻¹/2 + 1 < ε⁻¹ - ε := by
  have h₁ := leafDiameter_nonneg m (1/m)
  have h₂ := leafDiameter_nonneg m a
  obtain ⟨hle,hs'⟩ := le_min_iff.mp hs
  have h := one_div_le_one_div_of_le he hs'
  rw [one_div ε,one_div (_⁻¹),inv_inv] at h
  linarith

theorem PointedComparison.leaf_buffer (C : PointedComparison G x H y ε)
    (ha : 0 < a) (hs : ε ≤ tubeThreshold m a)
    (hA : A.Einstein m S) (hS : 1/(m:ℝ) ≤ S) (hB : B.Einstein m R) (hR : a ≤ R)
    {q : N} (hq : q ∈ A.tube y (ε⁻¹/4)) (z : B.X) {r : ℝ} (hr : r ≤ 1) :
    riemannianBallOf H (B.leaf q z) r ⊆ C.V := by
  have he := C.positive
  obtain ⟨h₃,h₄,_⟩ := tube_margins he hs
  have hi : q ∈ riemannianBallOf H y (ε⁻¹/3) :=
    A.tube_subset_ball (hA.maximal_small hS) (leafDiameter_nonneg _ _) (by positivity) h₃ hq
  have hl : B.leaf q z ∈ riemannianBallOf H y (ε⁻¹/2) :=
    B.contains (hB.small ha hR) (leafDiameter_nonneg _ _) (by positivity)
      h₄ (Set.Subset.refl _) hi z
  intro w hw
  apply C.target_inner
  apply lt_of_le_of_lt (riemannianEDistOf_triangle H y (B.leaf q z) w)
  change riemannianEDistOf H y (B.leaf q z) < _ at hl
  change riemannianEDistOf H (B.leaf q z) w < _ at hw
  apply lt_of_le_of_lt (add_le_add hl.le (hw.le.trans (ENNReal.ofReal_le_ofReal hr)))
  rw [← ENNReal.ofReal_add (by positivity) zero_le_one]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr (unit_margin he hs)

end Paper
end AncientKRF
end

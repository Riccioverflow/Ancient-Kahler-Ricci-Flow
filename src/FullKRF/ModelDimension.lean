import FullKRF.StripTest
import FullKRF.LowFactors

/-! # Uniform preservation of both model dimensions under pointed closeness -/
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


/-- The dimension conclusion of Lemma 2.13, with a threshold depending
only on ambient dimension. Neither the number of isometry classes nor a
bound for the size of the covering group is used. -/
theorem lemma_2_13_dimension (n : ℕ) :
    ∃ e : ℝ, 0 < e ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    (P : RealPresentation G) (Q : RealPresentation H)
    {x : M} {y : N} {ε : ℝ}, ε ≤ e → RealClose G x H y ε →
    P.k = Q.k ∧ P.m = Q.m := by
  obtain ⟨δ,hδ,hfit⟩ := FlatTest.threshold n
  let T := compactWidth n / δ + 1
  have hw := compactWidth_nonneg n
  have hp : 0 < T := by unfold T; positivity
  have ht : compactWidth n ≤ T*δ := by
    unfold T
    rw [add_mul,div_mul_cancel₀ _ hδ.ne']
    linarith
  obtain ⟨e,he,hs⟩ := strip_threshold n (by positivity : 0 < 3*T)
    (by positivity : 0 < min δ 1)
  refine ⟨e,he,?_⟩
  intro M _ _ _ _ G N _ _ _ _ H P Q x y ε hε hc
  have h₀ := hc.choose.positive
  obtain ⟨hd,hL,hR⟩ := hs ε h₀ hε
  obtain ⟨a,b,⟨U⟩⟩ := P.pair_of_close Q (by positivity : 0 < 3*T) hc hd hR
  have hl : 0 ≤ 1+2*((n:ℝ)*ε) := by positivity
  have hl' : 1+2*((n:ℝ)*ε) ≤ 2 := by linarith
  have hu : 1+2*((n:ℝ)*ε) ≤ 1+δ := by linarith [min_le_left δ 1]
  have h₁ := P.dim
  have h₂ := Q.dim
  have hP : P.m ≤ n := by omega
  have hQ : Q.m ≤ n := by omega
  have hPQ := hfit _ _ hP hQ (U.fits hp Q.width ht hl hl' hu)
  have hQP := hfit _ _ hQ hP (U.rev.fits hp P.width ht hl hl' hu)
  exact ⟨by omega,by omega⟩

/-- If either compact factor has dimension at most three, the dimension
test and roundness yield the entire isometry conclusion. -/
theorem lemma_2_13_one_low (n : ℕ) :
    ∃ e : ℝ, 0 < e ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    (P : RealPresentation G) (Q : RealPresentation H)
    {x : M} {y : N} {ε : ℝ}, ε ≤ e → RealClose G x H y ε →
    (P.k ≤ 3 ∨ Q.k ≤ 3) → P.N.Isometric Q.N := by
  obtain ⟨e,he,ht⟩ := lemma_2_13_dimension.{u,v} n
  obtain ⟨d,hd,hs⟩ := lemma_2_13_low_factors.{u,v} n
  refine ⟨min e d,lt_min he hd,?_⟩
  intro M _ _ _ _ G N _ _ _ _ H P Q x y ε hε hc h
  obtain ⟨hk,_⟩ := ht P Q (hε.trans (min_le_left _ _)) hc
  exact hs P Q (by omega) (by omega) (hε.trans (min_le_right _ _)) hc

theorem close_model_scalar (n : ℕ) :
    ∃ e : ℝ, 0 < e ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    (_P : RealPresentation G) (_Q : RealPresentation H)
    {x : M} {y : N} {ε : ℝ}, ε ≤ e → RealClose G x H y ε →
    ∀ p q, metricScalarAt G p = metricScalarAt H q := by
  obtain ⟨e,he,ht⟩ := lemma_2_13_dimension.{u,v} n
  refine ⟨e,he,?_⟩
  intro M _ _ _ _ G N _ _ _ _ H P Q x y ε hε hc p q
  rw [P.scalar,Q.scalar,(ht P Q hε hc).1]

end Paper
end AncientKRF
end

import FullKRF.FactorApprox
import FullKRF.FixedFactors

/-! # Separation for finite families of compact factors, with no finiteness assumption on the quotients -/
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


namespace RealFactor

theorem eventually_isometric {k j : ℕ} (A : RealFactor.{u} k) (B : RealFactor.{v} j) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), A.Approx B δ → A.Isometric B := by
  by_cases h : A.Isometric B
  · exact Eventually.of_forall fun _ _ => h
  have hn : ¬ ∀ t : ℝ, 0 < t → A.Approx B t :=
    fun he => h (A.isometric_of_approx B he)
  push Not at hn
  obtain ⟨t,hp,ht⟩ := hn
  filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)]
    with δ hδ hlt
  intro ha
  exact (ht (ha.mono hδ (le_of_lt hlt))).elim

abbrev Packed := Σ k, RealFactor.{u} k

theorem separate_finite {I J : Type*} [Finite I] [Finite J]
    (A : I → Packed.{u}) (B : J → Packed.{v}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, (A i).2.Approx (B j).2 δ → (A i).2.Isometric (B j).2 := by
  have h : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ),
      ∀ i j, (A i).2.Approx (B j).2 δ → (A i).2.Isometric (B j).2 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_isometric _ _
  exact (eventually_mem_nhdsWithin.and h).exists

end RealFactor

/-- A tolerance that gives a specified error on the compact factors.
The choice is uniform in the quotient, its group, both factors and both basepoints. -/
theorem uniform_factor_error (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    (P : RealPresentation G) (Q : RealPresentation H)
    {x : M} {y : N} {ε : ℝ}, ε ≤ e → RealClose G x H y ε → P.N.Approx Q.N δ := by
  obtain ⟨R,hr,η,hη,hu⟩ :=
    RealFactor.uniform_approx.{u,v} (compactWidth_nonneg n) hδ
  obtain ⟨e,hp,he⟩ := strip_threshold n hr hη
  refine ⟨e,hp,?_⟩
  intro M _ _ _ _ G N _ _ _ _ H P Q x y ε hε hc
  have h₀ := hc.choose.positive
  obtain ⟨hs,hl,hw⟩ := he ε h₀ hε
  obtain ⟨a,b,⟨U⟩⟩ := P.pair_of_close Q hr hc hs hw
  exact hu P.N Q.N a b (1+2*((n:ℝ)*ε)) P.width Q.width (by positivity) (by linarith) U

/-- Only finitely many compact factors are needed. This reduction does
not require finiteness of the quotient groups up to conjugacy. -/
theorem lemma_2_13_of_finite_factors (n : ℕ) {I J : Type*} [Finite I] [Finite J]
    (A : I → RealFactor.Packed.{u}) (B : J → RealFactor.Packed.{v}) :
    ∃ e : ℝ, 0 < e ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    (P : RealPresentation G) (Q : RealPresentation H),
    (∃ i, P.N.Isometric (A i).2) → (∃ j, Q.N.Isometric (B j).2) →
    ∀ {x : M} {y : N} {ε : ℝ}, ε ≤ e → RealClose G x H y ε → P.N.Isometric Q.N := by
  obtain ⟨δ,hδ,hsep⟩ := RealFactor.separate_finite A B
  obtain ⟨e,hp,he⟩ := uniform_factor_error.{u,v} n hδ
  refine ⟨e,hp,?_⟩
  intro M _ _ _ _ G N _ _ _ _ H P Q ha hb x y ε hε hc
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  exact (hi.trans (hsep i j ((he P Q hε hc).transfer hi hj))).trans hj.symm

end Paper
end AncientKRF
end

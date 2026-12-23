import FullKRF.FactorRound
import FullKRF.FactorSeparation

/-! # Lemma 2.13 for low-dimensional compact factors -/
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

/-- At most one representative for each of dimensions zero, two and three. -/
theorem finite_low :
    ∃ (I : Type) (_ : Finite I) (A : I → Packed.{u}),
      ∀ {k : ℕ} (D : RealFactor.{u} k), k ≤ 3 → ∃ i, D.Isometric (A i).2 := by
  let I := {k : Fin 4 // Nonempty (RealFactor.{u} k.val)}
  let A : I → Packed.{u} := fun i => ⟨i.val.val,Classical.choice i.property⟩
  refine ⟨I,inferInstance,A,?_⟩
  intro k D hk
  let i : I := ⟨⟨k,by omega⟩,⟨D⟩⟩
  exact ⟨i,D.isometric_low (A i).2 hk⟩

end RealFactor

theorem RealPresentation.k_lt_of_noncompact {n : ℕ}
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] {G : SmoothRiemannianMetric (𝓡 n) M}
    (P : RealPresentation G) (hn : ¬ CompactSpace M) : P.k < n := by
  have hm : P.m ≠ 0 := by
    intro hm
    let : CompactSpace (EuclideanSpace ℝ (Fin P.m)) := by
      rw [hm]
      infer_instance
    have h := isCompact_range P.cover.continuous
    rw [P.surj.range_eq] at h
    exact hn (isCompact_univ_iff.mp h)
  have hd := P.dim
  omega

/-- Uniformly over all quotients whose two compact factors have dimension at most three. -/
theorem lemma_2_13_low_factors (n : ℕ) :
    ∃ e : ℝ, 0 < e ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    (P : RealPresentation G) (Q : RealPresentation H), P.k ≤ 3 → Q.k ≤ 3 →
    ∀ {x : M} {y : N} {ε : ℝ}, ε ≤ e → RealClose G x H y ε → P.N.Isometric Q.N := by
  obtain ⟨I,hI,A,hA⟩ := RealFactor.finite_low.{u}
  obtain ⟨J,hJ,B,hB⟩ := RealFactor.finite_low.{v}
  obtain ⟨e,hp,he⟩ := lemma_2_13_of_finite_factors n A B
  refine ⟨e,hp,?_⟩
  intro M _ _ _ _ G N _ _ _ _ H P Q ha hb
  exact he P Q (hA _ ha) (hB _ hb)

/-- The threshold depends only on n. Noncompact dimensions up to four
are included, and no noncollapsing bound is necessary here. -/
theorem lemma_2_13_low (n : ℕ) :
    ∃ e : ℝ, 0 < e ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    (P : RealPresentation G) (Q : RealPresentation H),
    (n ≤ 3 ∨ (n ≤ 4 ∧ ¬ CompactSpace M ∧ ¬ CompactSpace N)) →
    ∀ {x : M} {y : N} {ε : ℝ}, ε ≤ e → RealClose G x H y ε → P.N.Isometric Q.N := by
  obtain ⟨e,hp,he⟩ := lemma_2_13_low_factors.{u,v} n
  refine ⟨e,hp,?_⟩
  intro M _ _ _ _ G N _ _ _ _ H P Q h x y ε hε hc
  rcases h with hn | ⟨hn,hM,hN⟩
  · have ha := P.dim
    have hb := Q.dim
    exact he P Q (by omega) (by omega) hε hc
  have ha := P.k_lt_of_noncompact hM
  have hb := Q.k_lt_of_noncompact hN
  exact he P Q (by omega) (by omega) hε hc

end Paper
end AncientKRF
end

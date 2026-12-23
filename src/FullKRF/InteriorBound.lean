import FullKRF.WindowObstruction
import FullKRF.InteriorSample

/-! # A uniform interior bound independent of the complete finite-time flow -/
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

theorem interior_index (n : ℕ) [NeZero n] (κ : ℝ) :
    ∃ i, ∀ P : FiniteSample.{u} n κ 4 i, P.rescaled.scalar (-depth n) P.p ≠ 1 := by
  by_contra! h
  choose D hD using h
  exact no_deep_samples D hD

theorem interior_bound (n : ℕ) [NeZero n] (κ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (S : SolutionFamily (I := 𝓡 n) (M := M)) (J : TangentJ (𝓡 n) M),
      FiniteKahler S J κ → ∀ t, ρ ≤ t → t + ρ ≤ 2 → ∀ x, S.scalar t x ≤ C := by
  obtain ⟨i,hi⟩ := interior_index.{u} n κ
  refine ⟨cutoff n i ρ,?_,?_⟩
  · have := depth_pos n
    unfold cutoff
    positivity
  intro X _ _ _ _ _ _ U K h r hr hr' y
  by_contra! hy
  obtain ⟨P,hp⟩ := h.sample hρ hr hr' y hy
  exact hi P hp

theorem past_bound [ConnectedSpace M] [NeZero n] (h : FiniteKahler S J κ) (ht : t < 2) :
    ∃ C : ℝ, ∀ s ∈ Icc (1/4:ℝ) t, ∀ x, S.scalar s x ≤ C := by
  obtain ⟨D,_,hd⟩ := interior_bound.{u} n κ
    (lt_min (by norm_num : (0:ℝ) < 1/4) (sub_pos.mpr ht))
  refine ⟨D,fun r hr => hd M S J h r ((min_le_left _ _).trans hr.1) ?_⟩
  linarith [hr.2,min_le_right (1/4:ℝ) (2-t)]

end FiniteKahler

end Paper
end AncientKRF
end

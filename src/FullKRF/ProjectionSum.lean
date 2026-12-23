import FullKRF.LocateSplit
import FullKRF.ProjectionMetric

/-! # The product metric and smoothness read off from the compact projections -/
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

namespace CompactBlock.Decomposition
variable {C : CompactBlock.{u}} (S : Decomposition C) (P : Placement G J C)
omit [SigmaCompactSpace M] [T2Space M]

theorem metric_sum (x : M) (v w : TangentSpace (𝓡 n) x) :
    ∑ i, (S.locate P i).form x v w = P.form x v w := by
  induction S with
  | atom A h => exact Fin.sum_univ_one (fun _ => P.form x v w)
  | split s l r hl hr =>
    exact (located_sum s l r P (fun {_} Q => Q.form x v w)).trans
      ((congrArg₂ (· + ·) (hl _) (hr _)).trans (P.form_split s x v w).symm)

universe v
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type v} [TopologicalSpace Y] [ChartedSpace E Y] {I : ModelWithCorners ℝ E E}

theorem smooth_assemble {f : Y → M} {U : Set Y}
    (h : ∀ i, ContMDiffOn I (𝓡 (S.factor i).d) ∞ ((S.locate P i).proj ∘ f) U) :
    ContMDiffOn I (𝓡 C.d) ∞ (P.proj ∘ f) U := by
  induction S with
  | atom A he => exact h (0 : Fin 1)
  | split s l r hl hr =>
    obtain ⟨h₁,h₂⟩ := (located_forall s l r P
      (fun _ {X} Q => ContMDiffOn I (𝓡 X.d) ∞ (Q.proj ∘ f) U)).mp h
    have ha := hl (P.left s) h₁
    have hb := hr (P.left s.swap) h₂
    refine (s.e.contMDiff.comp_contMDiffOn (ha.prodMk hb)).congr ?_
    intro x _
    exact (s.e.apply_symm_apply _).symm

end CompactBlock.Decomposition

end Paper
end AncientKRF
end

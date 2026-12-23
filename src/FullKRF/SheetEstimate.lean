import FullKRF.ChartPull
import FullKRF.ChartSheet
import FullKRF.PowerIntegral

/-! # Integrated comparison on a full model leaf in the target chart -/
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
namespace PointedComparison
variable (C : PointedComparison G x H y ε)


variable {l : ℕ} {L : TangentJ (𝓡 B.d) B.X}

theorem sheet_estimate (k : IsKahler G J) (k' : IsKahler H K)
    (he : ∀ z : C.U, C.complexSq J K z + C.errorSq z ≤ ε^2)
    (hε : 4*((n:ℝ)+1)*ε ≤ 1)
    (hL : IsKahler B.g L) (hB : B.Holomorphic L K) (hd : 2*l = B.d)
    (hl : l ≤ m) (q : N) (hq : ∀ z, B.leaf q z ∈ C.V) :
    let e := cost m * (4*((n:ℝ)+1)*ε)
    let I := period hL hd G J (C.sheet B q hq)
    (1-e) * vol B.g ≤ I ∧ I ≤ (1+e) * vol B.g := by
  have hp := C.positive
  have hn : (n:ℝ)*ε ≤ 1/2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine period_estimate hL hd k (C.sheet_smooth B q hq) hl (by positivity) hε ?_
  intro z v w hv hw
  have h := C.compare_pull k' he hn (C.sheetIn_smooth B q hq) (C.sheet_model B q hq)
    z v w (by rw [B.leaf_isometric]; exact hv) (by rw [B.leaf_isometric]; exact hw)
  have hm : pull (n := B.d) H K (B.leaf q) z v w = form B.g L z v w := B.leaf_form q z v w hB
  rw [hm] at h
  exact h

end PointedComparison

end Paper
end AncientKRF
end

import FullKRF.LeafTensor
import FullKRF.CurvatureSum

/-! # Disjoint compact directions and the action of the complex structure on projections -/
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

open CurvatureTrace
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
namespace ProductMarking
variable {m : ℕ} {D : MarkedFactors G J m} (h : ProductMarking J m κ D) (x : M)
local notation "V" => TangentSpace (𝓡 n) x

include h in
theorem pr_complex (i : Fin D.count) (v : V) :
    (D.B i).pr x (J x v) = D.K i (D.proj i x) ((D.B i).pr x v) := by
  obtain ⟨l,⟨E⟩⟩ := h.coordinates
  simpa only [D.deriv_proj] using E.compact_complex i x v

include h in
theorem orthogonal (i j : Fin D.count) (hne : i ≠ j)
    (v : TangentSpace (𝓡 (D.B i).d) (D.proj i x)) :
    (D.B j).pr x ((D.B i).inc x v) = 0 := by
  let u := (D.B i).inc x v
  have hn (k : Fin D.count) (_ : k ∈ Finset.univ) : 0 ≤ D.part k x u u :=
    metric_inner_self_nonneg _ _ _
  have hb := (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i,j} : Finset (Fin D.count))) (fun k hk _ => hn k hk)).trans
    (h.part_bound x u)
  rw [Finset.sum_pair hne] at hb
  have he : D.part i x u u = G.inner x u u := by
    unfold MarkedFactors.part u
    rw [D.deriv_proj,(D.B i).pr_inc,(D.B i).iso]
    rfl
  rw [he] at hb
  have hz : D.part j x u u ≤ 0 := by linarith only [hb]
  unfold MarkedFactors.part at hz
  rw [D.deriv_proj] at hz
  by_contra hf
  exact (not_lt_of_ge hz) ((D.B j).g.pos _ _ hf)

include h in
theorem curv_parts (u v w : V) :
    G.inner x (operator G x u v w) (operator G x u v w) =
      ∑ i, (D.B i).g.inner (D.proj i x) ((D.B i).pr x (operator G x u v w))
        ((D.B i).pr x (operator G x u v w)) := by
  rw [h.curv_sum]
  simp only [MarkedFactors.part,D.deriv_proj]

end ProductMarking

end Paper
end AncientKRF
end

import FullKRF.UniformInterior

/-! # Select the pointwise tolerance and the radius needed for a whole source leaf -/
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

open PointedFactor CurvatureTrace Rigidity
open DifferentialGeometry.Geometry.Curvature.Bounds
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace Overlap
variable {n m : ℕ} {κ ε : ℝ}

open FormPower

theorem matching_tolerance (m : ℕ) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧ cost m * δ < 1 ∧
      Real.sqrt (2*δ) * leafDiameter m a < r := by
  have hδ : ∀ᶠ δ in 𝓝 (0:ℝ), δ ≤ 1/8 := ge_mem_nhds (by norm_num)
  have hc : ∀ᶠ δ in 𝓝 (0:ℝ), cost m * δ < 1 :=
    ((continuous_const.mul continuous_id').tendsto _).eventually (gt_mem_nhds (by simp))
  have h : Continuous (fun δ : ℝ => Real.sqrt (2*δ) * leafDiameter m a) := by fun_prop
  have ht := (h.tendsto 0).eventually (gt_mem_nhds (show Real.sqrt (2*0) * leafDiameter m a < r
    by simpa using hr))
  obtain ⟨δ,hp,hδ',hc',ht'⟩ :=
    ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
      ((hδ.and (hc.and ht)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨δ,hp,hδ',hc',ht'⟩

theorem Sequence.matching_index (q : Sequence.{u} n m κ) {a r δ : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hδ : 0 < δ) :
    ∃ i, leafDiameter m a < (q.err i)⁻¹/16 ∧ q.err i ≤ tubeThreshold m a ∧
      q.err i ≤ tubeThreshold m (a/2) ∧
      ∀ p : Interior.{u} n m κ (q.err i), p.Good a r δ := by
  have ht := q.tends.mono_right nhdsWithin_le_nhds
  have hx : Tendsto (fun i => (q.err i)⁻¹/16) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact (tendsto_inv_nhdsGT_zero.comp q.tends).atTop_mul_const (by norm_num)
  exact ((hx.eventually (eventually_gt_atTop (leafDiameter m a))).and
    ((ht.eventually (ge_mem_nhds (tubeThreshold_pos m a))).and
      ((ht.eventually (ge_mem_nhds (tubeThreshold_pos m (a/2)))).and
        (q.tends.eventually (Interior.good_eventually n m κ ha hr hδ))))).exists

end Overlap

end Paper
end AncientKRF
end

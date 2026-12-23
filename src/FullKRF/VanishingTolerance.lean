import FullKRF.MarkedOverlap

/-! # A common error function for uniform chart estimates -/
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

/-- Select one tolerance for each input size. The property at the selected
tolerance can quantify over every chart, factor, and pair of basepoints. -/
theorem vanishing_tolerance (P : ℝ → ℝ → Prop)
    (h : ∀ r : ℝ, 0 < r → ∃ b : ℝ, 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ b → P ε r) :
    ∃ (η : ℝ → ℝ) (b : ℝ), 0 < b ∧ Tendsto η (𝓝[>] 0) (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ b → 0 < η ε ∧ P ε (η ε) := by
  classical
  let S (ε : ℝ) := {r : ℝ | 0 < r ∧ P ε r}
  have hl (ε : ℝ) : BddBelow (S ε) := ⟨0,fun _ hr => hr.1.le⟩
  obtain ⟨b,hb,hb'⟩ := h 1 one_pos
  have sel (ε : ℝ) :
      ∃ r : ℝ, 0 < ε → ε ≤ b → r ∈ S ε ∧ r < sInf (S ε) + ε := by
    by_cases ht : 0 < ε ∧ ε ≤ b
    · have hn : (S ε).Nonempty := ⟨1,one_pos,hb' ε ht.1 ht.2⟩
      obtain ⟨r,hr,hu⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right (sInf (S ε)) ht.1)
      exact ⟨r,fun _ _ => ⟨hr,hu⟩⟩
    exact ⟨1,fun he he' => False.elim (ht ⟨he,he'⟩)⟩
  choose η hη using sel
  refine ⟨η,b,hb,?_,fun ε he he' => (hη ε he he').1⟩
  apply Metric.tendsto_nhds.mpr
  intro d hd
  obtain ⟨b',hb'',hh⟩ := h (d/2) (half_pos hd)
  have hu : Iio (min b (min b' (d/2))) ∈ 𝓝[>] (0:ℝ) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min hb (lt_min hb'' (half_pos hd))))
  filter_upwards [self_mem_nhdsWithin,hu] with ε he he'
  obtain ⟨he₁,he₂,he₃⟩ := show ε < b ∧ ε < b' ∧ ε < d/2 by
    simpa only [mem_Iio,lt_min_iff] using he'
  obtain ⟨hr,hu'⟩ := hη ε he he₁.le
  have hi := csInf_le (hl ε) (show d/2 ∈ S ε from ⟨half_pos hd,hh ε he he₂.le⟩)
  rw [Real.dist_eq,sub_zero,abs_of_pos hr.1]
  linarith

end Paper
end AncientKRF
end

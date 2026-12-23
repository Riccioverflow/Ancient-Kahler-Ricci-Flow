import KRFPropagation.Scaled
import KRFPropagation.Potential
import DifferentialGeometry.Geometry.Metric.Distance.CompactImage

/-! # Uniform reduced length bounds for compact Type I solutions -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

namespace AncientKRF.Reduced

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 900000

open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open Set Filter
open scoped Topology

open Harnack.Height DifferentialGeometry.RicciFlow.Perelman
variable [SigmaCompactSpace M] [ConnectedSpace M] {F : AncientFlow I M} {κ : ℝ}

theorem compact_upper [CompactSpace M] (h : F.KappaSolution J κ)
    (hdc : F.IsTypeI) (hd : 2 ≤ Module.finrank ℝ E) (p : M) :
    ∃ A : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ y : M, redLength F.S 0 p y T ≤ A := by
  obtain ⟨K,hK,k⟩ := Propagation.cap_of_decay hdc
  obtain ⟨R,hR,hb⟩ := exists_uniform_riemannianEDistOf_bound_of_compact_preconnected
    (F.S.metric 0) (ContinuousMap.id M) p
  let D := distortion (Module.finrank ℝ E) K
  refine ⟨K^2 + (R+D)^2/4,?_⟩
  intro T hT y
  have ht : 0 < T := zero_lt_one.trans_le hT
  have he : radius F.S p 0 y ≤ R := by
    unfold radius
    rw [riemannianEDistOf_comm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb y)).trans_eq (ENNReal.toReal_ofReal hR)
  have hs : 1 ≤ Real.sqrt T := by simpa using Real.sqrt_le_sqrt hT
  have hl : radius F.S p (0-T) y / Real.sqrt T ≤ R + D := by
    rw [div_le_iff₀ (by positivity), add_mul]
    exact (additive_growth h k hK hd le_rfl ht p y).trans
      (add_le_add (he.trans (le_mul_of_one_le_right hR hs)) le_rfl)
  refine (normalized_upper h k le_rfl ht p y).trans ?_
  rw [slice_radius]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)) hl 2)
    (by norm_num))

end AncientKRF.Reduced
end

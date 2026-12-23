import KRFRank.ScalarBall
import KRFRank.ScalarOne
import KRFRank.Balls

/-! # Scalar curvature throughout parabolic balls on noncompact complex surfaces -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set

open DifferentialGeometry.Geometry.Metric.Convergence


open Whole DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
set_option backward.isDefEq.respectTransparency false

/-- No subsequence or restriction on the radius multiplier is needed. -/
theorem scalar_on_balls_four (h : F.KappaSolution J κ) (hc : ¬CompactSpace M)
    (hd : n = 4) (hf : ¬ ∀ y, ComplexEuclidean F J y)
    (p : M) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ y, Harnack.Height.radius F.S p (-T) y ≤ R * Real.sqrt T →
      |T * F.S.scalar (-T) y - 1| < ε := by
  by_contra! hb
  choose T hT y hy hy' using fun i : ℕ => frequently_atTop.mp hb ((i:ℝ)+1)
  have ht (i) : 0 < T i := lt_of_lt_of_le (by positivity) (hT i)
  have hu : Tendsto T atTop atTop := tendsto_atTop_mono
    (fun i => (le_add_of_nonneg_right zero_le_one).trans (hT i)) tendsto_natCast_atTop_atTop
  obtain ⟨_,_,c,f,W,hl⟩ := (flat_or_marked_blowdown h p ht hu).resolve_left hf
  obtain ⟨i,hi⟩ := (scalar_limit_ball c 1 (hl.scalar_one_four h hc hd) R hε).exists
  let j := c.compactness.subseq i
  apply (hy' j).not_gt
  apply hi
  rw [anchor_metric,slice_radius,zero_sub]
  exact (div_le_iff₀ (Real.sqrt_pos.mpr (ht j))).mpr (hy j)

theorem scalar_on_terminal_balls_four (h : F.KappaSolution J κ) (hc : ¬CompactSpace M)
    (hd : n = 4) (hf : ¬ ∀ y, ComplexEuclidean F J y)
    (p : M) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ y, Harnack.Height.radius F.S y 0 p ≤ R * Real.sqrt T →
      |T * F.S.scalar (-T) y - 1| < ε := by
  obtain ⟨K,hk,k⟩ := Propagation.cap_of_decay h.typeI
  have hd₂ : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa using noncompact_dim h hc p
  let D := distortion (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) K
  filter_upwards [scalar_on_balls_four h hc hd hf p (R+D) hε,eventually_gt_atTop (0:ℝ)] with T hT ht y hy
  apply hT
  have hg := additive_growth h k hk hd₂ le_rfl ht p y
  rw [zero_sub] at hg
  rw [add_mul]
  apply hg.trans
  apply add_le_add _ le_rfl
  unfold Harnack.Height.radius
  rw [riemannianEDistOf_comm]
  exact hy

theorem scalar_tendsto_one_four (h : F.KappaSolution J κ) (hc : ¬CompactSpace M)
    (hd : n = 4) (hf : ¬ ∀ y, ComplexEuclidean F J y) (p : M) :
    Tendsto (fun T => T * F.S.scalar (-T) p) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [scalar_on_balls_four h hc hd hf p 0 hε] with T hT
  rw [Real.dist_eq]
  exact hT p (by simp [Harnack.Height.radius,riemannianEDistOf_self])

end Backward
end AncientKRF
end

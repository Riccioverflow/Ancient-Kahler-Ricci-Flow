import FullKRF.FactorDistance
import FullKRF.ChartCover
import FullKRF.RealFiberDistance
import DifferentialGeometry.Geometry.Metric.RestrictionDistance

/-! # Model strips, projection and exact distances on inner strips -/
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

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    {P : RealPresentation G} {Q : RealPresentation H}
    {x : M} {y : N} {p : P.V} {q : Q.V} {ε r s : ℝ}


namespace RealPresentation
omit [T2Space M]
variable (P) (a : P.N.total P.m) {R W : ℝ}

def strip (r : ℝ) : TopologicalSpace.Opens (P.N.total P.m) :=
  ⟨P.box a.2 r,Metric.isOpen_ball.preimage continuous_snd⟩

theorem strip_iff {z : P.N.total P.m} :
    z ∈ P.strip a r ↔ dist z.2 a.2 < r := Iff.rfl

theorem strip_finite {z w : P.N.total P.m} :
    ENNReal.ofReal (P.N.D z w) = riemannianEDistOf (P.N.bar P.m) z w :=
  ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ _ _)

theorem strip_contains (r : ℝ) :
    riemannianBallOf (P.N.bar P.m) a r ⊆ (P.strip a r : Set (P.N.total P.m)) := by
  intro z hz
  apply (P.strip_iff a).mpr
  change riemannianEDistOf (P.N.bar P.m) a z < ENNReal.ofReal r at hz
  rw [← P.strip_finite] at hz
  rw [dist_comm]
  exact (P.N.snd_le a z).trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (P.N.D_nonneg _ _)).mp hz)

theorem strip_radius (hw : ∀ x y, P.N.d x y ≤ W) {z : P.N.total P.m}
    (hz : dist z.2 a.2 < r) : P.N.D a z < W+r := by
  rw [P.N.D_comm]
  exact (P.N.D_le_add z a).trans_lt (add_lt_add_of_le_of_lt (hw _ _) hz)

theorem strip_source {U : TopologicalSpace.Opens M}
    (hi : riemannianBallOf G (P.projection a) (ε⁻¹-ε) ⊆ (U : Set M))
    (hw : ∀ x y, P.N.d x y ≤ W) (hr : W+r ≤ ε⁻¹-ε) (z : P.strip a r) :
    P.projection z.val ∈ U := by
  apply hi
  apply (P.projection_le _ _).trans_lt
  rw [← P.strip_finite]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (P.N.D_nonneg _ _)).mpr
    ((P.strip_radius a hw z.property).trans_le hr)

theorem strip_distance (hw : ∀ x y, P.N.d x y ≤ W) (hp : 0 ≤ W) (hr : 0 < R)
    (x y : P.strip a (6*(W+R))) (hx : dist x.val.2 a.2 < R) (hy : dist y.val.2 a.2 < R) :
    riemannianEDistOf ((P.N.bar P.m).restrictOpen (P.strip a (6*(W+R)))) x y =
      riemannianEDistOf (P.N.bar P.m) x.val y.val := by
  apply riemannianEDistOf_restrictOpen_eq_of_mem_ball _ _ _ _ (ρ := 3*(W+R))
  · intro z hz
    apply (P.strip_iff _).mpr
    have h := P.N.snd_le x.val z
    change riemannianEDistOf (P.N.bar P.m) x.val z < ENNReal.ofReal (3*(W+R)) at hz
    rw [← P.strip_finite] at hz
    have hu := h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (P.N.D_nonneg _ _)).mp hz)
    linarith [dist_triangle z.2 x.val.2 a.2,dist_comm x.val.2 z.2]
  rw [← P.strip_finite]
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (P.N.D_nonneg _ _)).mpr
  apply (P.N.D_le_add _ _).trans_lt
  linarith [hw x.val.1 y.val.1,dist_triangle x.val.2 a.2 y.val.2,dist_comm a.2 y.val.2]

end RealPresentation

end Paper
end AncientKRF
end

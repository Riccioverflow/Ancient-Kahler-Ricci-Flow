import FullKRF.FlowEndpoint
import FullKRF.CanonicalRicci

/-! # Preserving the Einstein equation through two common time slices -/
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

variable {n : ℕ} {κ b t : ℝ}
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {B : KahlerSequence.{u} n κ}


open TwoPlanes

theorem kappa_affine {X : Type u} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
    [T2Space X] [SigmaCompactSpace X] [ConnectedSpace X]
    {F : AncientFlow (𝓡 n) X} {J : TangentJ (𝓡 n) X} (h : F.KappaSolution J κ) :
    AffineEvolution F :=
  fun _ ht x v w => (affine_metric_of_scalar h.kahler h.bk
    (fun _ hs => h.theorem_3_3.scalar_constant hs.le) ht x v w).2

namespace FlowExtraction
variable (c : FlowExtraction B) [NeZero n]

theorem affine : AffineEvolution c.ancient := by
  let : ConnectedSpace c.P.M := c.connected
  exact kappa_affine c.solution

theorem ricci_converges (x : c.P.M) (v w : TangentSpace (𝓡 n) x) :
    Tendsto (fun i => ricciTensor ((B.flow (c.index i)).S.metric 0) (c.map i x)
      (c.dmap i x v) (c.dmap i x w)) atTop (𝓝 (ricciTensor (c.S.metric 0) x v w)) := by
  have h : (-1:ℝ) ≤ 0 := by norm_num
  have hlim := ((c.pull_converges h x v w).sub (c.pull_converges (le_refl 0) x v w)).div_const 2
  have he : ((c.S.metric (-1)).inner x v w - (c.S.metric 0).inner x v w) / 2 =
      ricciTensor (c.S.metric 0) x v w := by
    have hi : (c.S.metric (-1)).inner x v w =
        (c.S.metric 0).inner x v w - 2 * (-1) * ricciTensor (c.S.metric 0) x v w :=
      c.affine _ h x v w
    rw [hi]
    ring
  rw [he] at hlim
  refine hlim.congr' (Eventually.of_forall ?_)
  intro i
  let H := B.flow (c.index i)
  change ((H.S.metric (-1)).inner (c.map i x) (c.dmap i x v) (c.dmap i x w) -
    (H.S.metric 0).inner (c.map i x) (c.dmap i x v) (c.dmap i x w)) / 2 =
    ricciTensor (H.S.metric 0) (c.map i x) (c.dmap i x v) (c.dmap i x w)
  have hi : AffineEvolution H := kappa_affine (B.data (c.index i)).solution
  rw [hi _ h]
  ring

theorem einstein (h : ∀ i, Einstein ((B.flow i).S.metric 0)
    ((B.flow i).S.scalar 0 (B.point i) / n)) :
    Einstein (c.S.metric 0) (c.S.scalar 0 c.P.basepoint / n) := by
  intro x v w
  have hl := ((c.scalar_converges (le_refl 0) c.P.basepoint).div_const (n:ℝ)).mul
    (c.pull_converges (le_refl 0) x v w)
  apply tendsto_nhds_unique (c.ricci_converges x v w)
  refine hl.congr' (Eventually.of_forall ?_)
  intro i
  simp only [c.center]
  exact (h (c.index i) (c.map i x) (c.dmap i x v) (c.dmap i x w)).symm

end FlowExtraction

end Paper
end AncientKRF
end

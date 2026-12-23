import FullKRF.RealBlowdown

/-! # Smooth strict approximations and null planes on a nonround blow-down -/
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
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
open RealBackward DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Metric.Convergence
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
open Isotropic.Deform

/-- The metric is the smooth limit on the entire manifold of strictly PIC₂ metrics. -/
def ApproximatedByStrict (G : SmoothRiemannianMetric (𝓡 n) M) : Prop :=
  ∃ g : ℕ → SmoothRiemannianMetric (𝓡 n) M,
    (∀ k, MetricCPConvergenceOn univ k g G G) ∧ ∀ᶠ i in atTop, StrictPIC2 (g i)

variable [SimplyConnectedSpace M] [CompactSpace M]
    [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] {B : Train F κ}

theorem approximated_blowdown (c : Seed B) (hd : 2 ≤ n)
    (hs : ∀ t < (0:ℝ), StrictPIC2 (F.S.metric t)) : ApproximatedByStrict (metric c 0) := by
  obtain ⟨g,hg,he⟩ := global_blowdown c hd
  refine ⟨g,hg,?_⟩
  filter_upwards [he] with i hi
  obtain ⟨e,he⟩ := hi
  rw [he,← strict_iff]
  exact ((strict_iff.mpr (hs _ (neg_lt_zero.mpr (B.pos _)))).scale
    (inv_pos.mpr (B.pos _))).pull e

theorem nonstrict_blowdown (c : Seed B) (h : ModuliLimit c)
    (hf : ¬ Symmetry.ParallelCurvature (F.S.metric 0)) :
    HasComplexNullPlane (metric c 0) ∧
    (∀ x, PIC2 (paperRm (metric c 0) x)) ∧ ∀ x, ¬ Isotropic.Deform.Jacobi.RotationHolonomy
      (metric c 0) x := by
  let : ConnectedSpace (space c).M := c.targetConn
  have hr := h.2.1.reference
  have hn : ¬ ∃ P : RealFlowCover F, P.k = n ∧ P.m = 0 := by
    rintro ⟨P,_⟩
    exact hf (B.sol.flow_iff_parallel.mp ⟨P⟩)
  have hx := (null_plane_of_unclassified c hr hn).2
  have hp := hr.pic
  have hm := no_rotations_of_unclassified c hr hn
  change HasComplexNullPlane (metric c (-1+1)) at hx
  change ∀ x, PIC2 (paperRm (metric c (-1+1)) x) at hp
  change ∀ x, ¬ Isotropic.Deform.Jacobi.RotationHolonomy (metric c (-1+1)) x at hm
  rw [neg_add_cancel] at hx hp hm
  exact ⟨hx,hp,hm⟩


end Paper
end AncientKRF
end

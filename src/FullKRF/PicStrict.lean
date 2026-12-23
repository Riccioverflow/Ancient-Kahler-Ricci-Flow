import FullKRF.PicRoundFloor
import FullKRF.PicNullRow

/-! # Strict complex sectional curvature and restriction to an isometric tangent subspace -/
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

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

omit [SigmaCompactSpace M]

def StrictPIC2 (G : SmoothRiemannianMetric Iₙ M) :=
  ∀ y : M, ∀ u v : TangentSpace Iₙ y × TangentSpace Iₙ y, Balanced G u v → 0 < sec G u v

theorem strict_iff : Strict G 0 ↔ StrictPIC2 G := by
  simp [Strict,StrictPIC2,pinch]

theorem StrictPIC2.weak (h : StrictPIC2 G) (y : M) : PIC2 (paperRm G y) := by
  intro u v
  refine ⟨sec G u v,?_,sec_cast _ _ _⟩
  obtain ⟨E,he⟩ := exists_orthonormal_basis G y
  obtain ⟨z,rfl⟩ := lift_onto he u
  obtain ⟨w,rfl⟩ := lift_onto he v
  have hc : (coordinates G E).PositiveCone := by
    apply of_ortho
    intro a b ha
    rw [← sec_lift]
    exact (h y _ _ ((lift_balanced he _ _).mpr ha)).le
  rw [sec_lift]
  exact hc _ _

omit [T2Space M] in
theorem StrictPIC2.restrict (h : StrictPIC2 G)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] {g : SmoothRiemannianMetric (𝓡 d) N} {y : N}
    (L : TangentSpace (𝓡 d) y →ₗ[ℝ] Tx)
    (hg : ∀ a b, G.inner x (L a) (L b) = g.inner y a b)
    (hr : ∀ a b c d, paperRm G x (L a) (L b) (L c) (L d) = paperRm g y a b c d)
    (u v : TangentSpace (𝓡 d) y × TangentSpace (𝓡 d) y) (hu : Balanced g u v) :
    0 < sec g u v := by
  have hb : Balanced G (L u.1,L u.2) (L v.1,L v.2) := by
    constructor
    · simpa only [mag,hg] using (show mag g u = 1 from hu.first)
    · simpa only [mag,hg] using (show mag g v = 1 from hu.second)
    simpa only [bil,starVec,map_neg,neg_apply,hg] using hu.perp
  simpa only [sec,starVec,extendCurvature,extendPair,← map_neg,hr] using h x _ _ hb

end Deform

end Isotropic

end Paper
end AncientKRF
end

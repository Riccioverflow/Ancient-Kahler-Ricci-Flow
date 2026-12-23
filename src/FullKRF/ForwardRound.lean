import FullKRF.ForwardEinstein
import FullKRF.ForwardStrictLimit
import FullKRF.PicRoundSlice
import FullKRF.FactorRound

/-! # Round terminal limit and the sphere topology of the compact strict branch -/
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
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

namespace Forward
variable [T2Space (TangentBundle (𝓡 n) M)]
variable {B : Samples n M}
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.RicciFlow.Compactness.Fields

open Isotropic Isotropic.Deform
open DifferentialGeometry.Geometry.Comparison.BonnetMyers

namespace Extract
variable (c : Extract B)
local notation "Iₙ" => (𝓡 n)
local notation "g₀" => c.S.metric 0

open TwoPlanes

theorem constant_sectional (h : Sharpening B) (hd : 3 ≤ n) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, ∀ a b : TangentSpace Iₙ x,
      metricRm04StandardAt (g₀) x a b b a = r *
        ((g₀).inner x a a * (g₀).inner x b b - (g₀).inner x a b * (g₀).inner x a b) := by
  let : ConnectedSpace c.P.M := c.connected
  let : CompactSpace c.P.M := c.compact_limit h hd
  have hp (x : c.P.M) : 0 < metricScalarAt (g₀) x := by rw [c.scalar_one h hd]; norm_num
  obtain ⟨s,hs,hg⟩ := h.initial
  have hi := c.strict_limit hs hg hp
  obtain ⟨_,r,hr,hr'⟩ := (c.sharp_floor h).round_slice hd
    (RiemannianMetricComplete.of_compact _) hp hi
  refine ⟨r,hr,?_⟩
  intro x a b
  rw [eq_inner_riem,hr']
  simp only [map_smul,smul_eq_mul,map_sub]
  ring

end Extract

local instance sphereRank (k : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k+1))) = k+1) :=
  ⟨finrank_euclideanSpace_fin⟩

omit [T2Space (TangentBundle (𝓡 n) M)] in
theorem sphere [CompactSpace M] [SimplyConnectedSpace M] (h : RealKappa F κ)
    (hi : StrictPIC2 (F.S.metric (-1))) (hd : 3 ≤ n) :
    Nonempty (M ≃ₘ⟮𝓡 n,𝓡 n⟯ UnitSphere n) := by
  let : NeZero n := ⟨by omega⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : T2Space (TangentBundle (𝓡 n) M) := inferInstance
  obtain ⟨T,P,hm⟩ := maximal h
  obtain ⟨B,hB⟩ := sharpening P h hi hm
  obtain ⟨c⟩ := B.extract
  let hc := c.compact_limit hB hd
  obtain ⟨_,e,_⟩ := (c.diffeos hc).exists
  let : SimplyConnectedSpace c.P.M :=
    e.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
  obtain ⟨r,hr,he⟩ := c.constant_sectional hB hd
  obtain ⟨d,_⟩ := exists_isometry_round_sphere_of_constant_positive_sectional_curvature
    (show 1 < n by omega) finrank_euclideanSpace_fin (c.S.metric 0) r hr he
  exact ⟨e.symm.trans d⟩

end Forward

end Paper
end AncientKRF
end

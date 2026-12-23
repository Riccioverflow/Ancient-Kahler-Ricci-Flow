import FullKRF.LimitEinstein

/-! # Positive Einstein limits give global comparison diffeomorphisms -/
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


open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open TwoPlanes
namespace FlowExtraction
variable (c : FlowExtraction B)

theorem compact [NeZero n] (h : ∀ i, Einstein ((B.flow i).S.metric 0)
    ((B.flow i).S.scalar 0 (B.point i) / n)) (hd : 2 ≤ n)
    (hp : 0 < c.S.scalar 0 c.P.basepoint) : CompactSpace c.P.M := by
  let : ConnectedSpace c.P.M := c.connected
  let : IsManifold (𝓡 n) 1 c.P.M :=
    IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  have hn : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hd
  have hd' : 0 < (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast (show 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) from hn))
  have ha : 0 < c.S.scalar 0 c.P.basepoint / n :=
    div_pos hp (by exact_mod_cast (show 0 < n by omega))
  apply bonnet_myers_compactSpace_of_complete_metric (c.S.metric 0) (c.complete_slice le_rfl)
    hn (div_pos ha hd')
  rw [mul_div_cancel₀ _ hd'.ne']
  intro x v
  exact le_of_eq ((c.einstein h) x v v).symm

theorem global_charts (hc : CompactSpace c.P.M) :
    ∀ᶠ i in atTop, ∃ e : c.P.M ≃ₘ⟮𝓡 n,𝓡 n⟯ B.M (c.index i), ⇑e = c.map i := by
  let : Nonempty c.P.M := ⟨c.P.basepoint⟩
  filter_upwards [c.sources isCompact_univ] with i hi
  exact Backward.onto_compact (c.chart i) hi


theorem euclidean [NeZero n] (hz : c.S.scalar 0 c.P.basepoint = 0) (p : c.P.M) :
    ComplexEuclidean c.ancient c.complex p := by
  let : ConnectedSpace c.P.M := c.connected
  let : IsManifold (𝓡 n) 1 c.P.M :=
    IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hs := c.solution
  apply hs.flat_model _ p
  intro t ht x
  have hu := AncientFlow.scalar_monotone_of_bounded hs.kahler hs.bk hs.bounded x
    (mem_Iic.mpr ht) (mem_Iic.mpr le_rfl) ht
  exact le_antisymm (hu.trans_eq ((hs.theorem_3_3.scalar_constant le_rfl x
    c.P.basepoint).trans hz)) (hs.curvature ht x).1

end FlowExtraction

end Paper
end AncientKRF
end

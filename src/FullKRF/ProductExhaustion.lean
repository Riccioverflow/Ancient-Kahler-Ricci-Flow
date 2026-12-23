import FullKRF.ProductChart
import FullKRF.ProductPull

/-! # Exhaustion of the full limit product and all pointed target balls -/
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


open Whole
variable {m : ℕ} {Q : ℕ → PointedModel.{u} n m κ}
    {D : ∀ i, MarkedFactors (Q i).H (Q i).J m}

namespace Factorwise
variable (c : Factorwise Q D)

theorem origin_mem (i : ℕ) : c.origin ∈ (c.chart i).source := fun j => c.base i j

theorem targets {R : ℝ} (hR : 0 < R) :
    ∀ᶠ i in atTop, riemannianClosedBallOf (c.src i).H (c.src i).p R ⊆ (c.chart i).target := by
  filter_upwards [c.ball hR] with i hi x hx j
  exact hi j x hx

theorem exhaust {K : Set c.W} (hk : IsCompact K) :
    ∀ᶠ i in atTop, ∃ U : Set c.W, IsOpen U ∧ K ⊆ U ∧ U ⊆ (c.chart i).source ∧
      ∀ x ∈ U, ∀ j, c.Agrees i j (x.1 j) := by
  let f (j : Fin c.I.k) (x : c.W) := x.1 j
  have hf (j : Fin c.I.k) : Continuous (f j) := (continuous_apply j).comp continuous_fst
  filter_upwards [c.pull (fun j => f j '' K) (fun j => hk.image (hf j))] with i hi
  choose V hv hK hs hp using hi
  refine ⟨{x | ∀ j, f j x ∈ V j},?_,fun x hx j => hK j ⟨x,hx,rfl⟩,
    fun x hx j => hs j (hx j),fun x hx j => hp j _ (hx j)⟩
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun j => (hv j).preimage (hf j)

end Factorwise

end Paper
end AncientKRF
end

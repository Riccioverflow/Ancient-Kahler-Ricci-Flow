import FullKRF.ProductChart

/-! # A single partial diffeomorphism in product convergence coordinates -/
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

theorem smooth_eval (j : Fin c.I.k) :
    ContMDiff c.model (𝓡 (c.I.dim j)) ∞ (fun x : c.W => x.1 j) := by
  have h : ContMDiff c.model (ModelWithCorners.pi (fun j => 𝓡 (c.I.dim j))) ∞
      (Prod.fst : c.W → ∀ j, (c.L j).X) := contMDiff_fst
  exact contMDiff_pi_iff.mp h j

theorem smooth_forward (i : ℕ) :
    ContMDiffOn c.model (𝓡 n) ∞ (c.forward i) (c.chart i).source := by
  let E := (∀ j, EuclideanSpace ℝ (Fin (c.I.dim j))) × CSpace c.flatDim
  let H := ModelProd (ModelPi (fun j => EuclideanSpace ℝ (Fin (c.I.dim j)))) (CSpace c.flatDim)
  let : ChartedSpace E c.W := inferInstanceAs (ChartedSpace H c.W)
  refine (c.coord i).assemble (E := E) (I := c.model) ?_ ?_
  · rw [show (c.coord i).z ∘ c.forward i = fun x : c.W => x.2 + (c.coord i).z (c.src i).p
      from funext (c.forward_flat i)]
    exact (contMDiff_snd.add contMDiff_const).contMDiffOn
  · intro k
    obtain ⟨j,rfl⟩ := (c.I.idx i).surjective k
    change ContMDiffOn c.model (𝓡 (c.leaf i j).d) ∞ (c.projection i j ∘ c.forward i) _
    rw [show c.projection i j ∘ c.forward i = (c.φ i j) ∘ (fun x : c.W => x.1 j)
      from funext (fun x => c.forward_proj i x j)]
    exact (c.φ i j).contMDiffOn.comp (c.smooth_eval j).contMDiffOn (fun _ hx => hx j)

theorem smooth_inverse (i : ℕ) :
    ContMDiffOn (𝓡 n) c.model ∞ (c.inverse i) (c.chart i).target := by
  have h : ContMDiffOn (𝓡 n) (ModelWithCorners.pi (fun j => 𝓡 (c.I.dim j))) ∞
      (fun y : (c.src i).X => fun j => (c.φ i j).symm (c.projection i j y))
      (c.chart i).target := by
    refine contMDiffOn_pi_iff.mpr (fun j => ?_)
    exact (c.φ i j).symm.contMDiffOn.comp ((c.data i).proj_smooth (c.I.idx i j)).contMDiffOn
      (fun _ hy => hy j)
  exact h.prodMk ((c.coord i).smooth.sub (contMDiff_const (c := (c.coord i).z (c.src i).p))).contMDiffOn

def productChart (i : ℕ) : PartialDiffeomorph c.model (𝓡 n) c.W (c.src i).X ∞ where
  toPartialEquiv := c.chart i
  open_source := c.open_domain i
  open_target := c.open_range i
  contMDiffOn_toFun := c.smooth_forward i
  contMDiffOn_invFun := c.smooth_inverse i

end Factorwise

end Paper
end AncientKRF
end

import FullKRF.ProductSmooth
import FullKRF.ProductExhaustion

/-! # Block components of the differential of the comparison maps -/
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

def component (j : Fin c.I.k) (x : c.W) (v : TangentSpace c.model x) :
    TangentSpace (𝓡 (c.I.dim j)) (x.1 j) :=
  mfderiv c.model (𝓡 (c.I.dim j)) (fun y : c.W => y.1 j) x v

def deriv (i : ℕ) (x : c.W) (v : TangentSpace c.model x) :
    TangentSpace (𝓡 n) (c.forward i x) :=
  mfderiv c.model (𝓡 n) (c.forward i) x v

variable {i : ℕ} {x : c.W}

theorem differentiable (hx : x ∈ (c.chart i).source) :
    MDifferentiableAt c.model (𝓡 n) (c.forward i) x :=
  (c.productChart i).mdifferentiableAt (by simp) hx

theorem deriv_component (hx : x ∈ (c.chart i).source) (j : Fin c.I.k)
    (v : TangentSpace c.model x) :
    mfderiv (𝓡 n) (𝓡 (c.leaf i j).d) (c.projection i j) (c.forward i x) (c.deriv i x v) =
    mfderiv (𝓡 (c.I.dim j)) (𝓡 (c.leaf i j).d) (c.φ i j) (x.1 j) (c.component j x v) := by
  have hp : MDifferentiableAt (𝓡 n) (𝓡 (c.leaf i j).d) (c.projection i j) (c.forward i x) :=
    ((c.data i).proj_smooth _).mdifferentiableAt (by simp)
  unfold deriv component
  rw [← mfderiv_comp_apply x hp (c.differentiable hx)]
  rw [show c.projection i j ∘ c.forward i = (c.φ i j) ∘ (fun x : c.W => x.1 j)
    from funext (fun y => c.forward_proj i y j)]
  exact mfderiv_comp_apply x ((c.φ i j).mdifferentiableAt (by simp) (hx j))
    ((c.smooth_eval j).mdifferentiableAt (by simp)) _

theorem deriv_flat (hx : x ∈ (c.chart i).source) (v : TangentSpace c.model x) :
    mfderiv (𝓡 n) 𝓘(ℝ,CSpace c.flatDim) (c.coord i).z (c.forward i x) (c.deriv i x v) = v.2 := by
  unfold deriv
  rw [← mfderiv_comp_apply x ((c.coord i).smooth.mdifferentiableAt (by simp))
    (c.differentiable hx)]
  let g := fun _ : c.W => (c.coord i).z (c.src i).p
  have he : (c.coord i).z ∘ c.forward i = Prod.snd + g := funext (c.forward_flat i)
  have hs : MDifferentiableAt c.model 𝓘(ℝ,CSpace c.flatDim) Prod.snd x :=
    mdifferentiableAt_snd
  have hg : MDifferentiableAt c.model 𝓘(ℝ,CSpace c.flatDim) g x := mdifferentiableAt_const
  rw [he]
  have h := mfderiv_add hs hg
  unfold g at h
  rw [mfderiv_const,add_zero,mfderiv_snd] at h
  exact DFunLike.congr_fun h v

end Factorwise

end Paper
end AncientKRF
end

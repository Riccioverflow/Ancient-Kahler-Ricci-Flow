import KRFRank.FramePoint
import KRFRank.SignedFrame

/-! # Evaluation of the metric and Hessian on common-base tuples -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
variable {J : TangentJ (𝓡 n) M}

open TwoPlanes DifferentialGeometry.Geometry.Operator
open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n

local notation "Rk" => Module.finrank ℝ Eu

local notation "TM" => TangentBundle I₁ M
local notation "Tw" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; Eu, Tw⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Geodesic.Equation
open TensorNabla TensorNabla.Regularity

variable {A : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M} {θ σ a b t r : ℝ} {x p q : M}
    {u v : TangentSpace (𝓡 n) x} {hk : IsKahler G J} {h : StrictShrinker G J f}


variable {ι : Type} [Fintype ι] [DecidableEq ι] {δ : ℝ}
  {e : ι → TangentSpace (𝓡 n) x}


namespace FramePoint
local notation "FP" => FramePoint n M ι

omit [Fintype ι] [DecidableEq ι] [T2Space M] in
theorem inner_cont (G : SmoothRiemannianMetric I₁ M) (i j : ι) :
    Continuous (fun w : FP => G.inner w.base (w.vec i) (w.vec j)) := by
  have h := (continuous_mixed (MetricCompatibility.Tensor.metricTensorField G)).comp
    (pair_cont i j)
  simp only [Function.comp_def,mixedOn,formAt_apply,
    MetricCompatibility.Tensor.metricTensorField_apply] at h
  exact h

omit [Fintype ι] [DecidableEq ι] in
theorem hessian_cont (G : SmoothRiemannianMetric I₁ M) (f : C^∞⟮I₁,M;ℝ⟯) :
    Continuous (fun w : FP => frameHess G f w.vec) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h := (continuous_mixed (HessField G f)).comp (pair_cont i j)
  simp only [Function.comp_def,mixedOn,formAt_apply,HessField,
    hessianSec_metricCov_eq_hessFun] at h
  exact h

omit [DecidableEq ι] in
theorem sign_cont (G : SmoothRiemannianMetric I₁ M) (f : C^∞⟮I₁,M;ℝ⟯)
    (σ : ℝ) (c : ι → ℝ) :
    Continuous (fun w : FP => σ * hessFun G f w.base (combination w.vec c) (combination w.vec c)) := by
  simp_rw [← frameHess_quad]
  exact continuous_const.mul ((frameQuad c).continuous.comp (hessian_cont G f))

end FramePoint

end Soliton
end AncientKRF
end

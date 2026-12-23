import KRFRank.PeakKernel
import KRFRank.FrameQuadratic

/-! # Orthonormal families in the fixed tangent space, with a Hessian bound -/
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


def combination (e : ι → Tw x) (c : ι → ℝ) : Tw x := ∑ i, c i • e i

def frameHess (G : SmoothRiemannianMetric I₁ M) (f : C^∞⟮I₁,M;ℝ⟯)
    (e : ι → Tw x) : ι → ι → ℝ := fun i j => hessFun G f x (e i) (e j)

omit [DecidableEq ι] [T2Space M] in
theorem frameHess_quad (G : SmoothRiemannianMetric I₁ M) (f : C^∞⟮I₁,M;ℝ⟯)
    (e : ι → Tw x) (c : ι → ℝ) :
    frameQuad c (frameHess G f e) = hessFun G f x (combination e c) (combination e c) := by
  rw [frameQuad_apply]
  unfold frameHess combination
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

structure SignedFrame (G : SmoothRiemannianMetric I₁ M) (f : C^∞⟮I₁,M;ℝ⟯)
    (A : M ≃ₘ⟮I₁,I₁⟯ M) (p : M) (σ δ : ℝ) (x : M) (e : ι → Tw x) : Prop where
  mem : x ∈ fixedComponent A p
  fixed : ∀ i, e i ∈ returnSpace A x
  orth : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0
  sign : ∀ c : ι → ℝ, ‖c‖ = 1 →
    δ ≤ σ * hessFun G f x (combination e c) (combination e c)

omit [T2Space M] in
theorem SignedFrame.independent (H : SignedFrame G f A p σ δ x e) : LinearIndependent ℝ e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hh := congrArg (G.inner x (e i)) hc
  simpa [map_sum,map_smul,smul_eq_mul,H.orth] using hh

omit [T2Space M] in
theorem SignedFrame.nonzero (H : SignedFrame G f A p σ δ x e)
    {c : ι → ℝ} (hc : ‖c‖ = 1) : combination e c ≠ 0 := by
  intro h
  have hz : c = 0 := funext ((Fintype.linearIndependent_iff.mp H.independent) c h)
  simp [hz] at hc

omit [T2Space M] in
theorem SignedFrame.weaken (H : SignedFrame G f A p σ δ x e) (hd : 0 ≤ δ) :
    SignedFrame G f A p σ 0 x e :=
  ⟨H.mem,H.fixed,H.orth,fun c hc => hd.trans (H.sign c hc)⟩

end Soliton
end AncientKRF
end

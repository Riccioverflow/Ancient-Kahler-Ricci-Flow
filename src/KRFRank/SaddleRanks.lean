import KRFRank.ThreeRanks
import KRFRank.EndDirection

/-! # The two extreme weights and the sum of three kernel dimensions -/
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

variable [CompactSpace M]

open EntropyRigidity
variable [NeZero n]


variable [ConnectedSpace M]

theorem FastSlice.saddle_ranks (H : FastSlice h p q r) (hx : gradFun G f x = 0)
    (hp : f p < f x) (hq : f x < f q) :
    ∃ (a b : ℝ) (v u : Tw x), G.inner x v v = 1 ∧ Weight G x v a ∧
      G.inner x u u = 1 ∧ Weight G x u b ∧ 0 < a ∧ b < 0 ∧ a-b ≤ r ∧
      (∀ w c, w ≠ 0 → Weight G x w c → b ≤ c ∧ c ≤ a) ∧
      q ∈ fixedComponent (action h.kahler f (2*Real.pi/|a|)) x ∧
      p ∈ fixedComponent (action h.kahler f (2*Real.pi/|b|)) x ∧
      Module.finrank ℝ (weightSpace G q 0) + 2 ≤ Module.finrank ℝ (weightSpace G x a) ∧
      Module.finrank ℝ (weightSpace G p 0) + 2 ≤ Module.finrank ℝ (weightSpace G x b) := by
  obtain ⟨a,v,hv,hv',ha,h₁,h₂,h₃,_⟩ :=
    H.end_direction (z := q) hx one_ne_zero (by simpa using hq) (fun y => by simpa using (H.range y).2)
  obtain ⟨b,u,hu,hu',hb,h₄,h₅,h₆,_⟩ := H.end_direction (σ := -1) (z := p) hx (by norm_num)
    (by simpa using hp) (fun y => by simpa using (H.range y).1)
  simp only [one_mul] at ha h₁
  simp only [neg_one_mul,neg_le_neg_iff,neg_pos] at hb h₄
  refine ⟨a,b,v,u,hv,hv',hu,hu',ha,hb,?_,fun w c h₀ hc => ?_,h₂,h₅,h₃,h₆⟩
  · exact H.bound.critical_width h.kahler h.soliton h.positive hx hv hv' hu hu'
  exact ⟨h₄ w c h₀ hc,h₁ w c h₀ hc⟩

theorem FastSlice.three_level_bound (H : FastSlice h p q r) (hx : gradFun G f x = 0)
    (hp : f p < f x) (hq : f x < f q) :
    Module.finrank ℝ (weightSpace G p 0) + Module.finrank ℝ (weightSpace G x 0) +
      Module.finrank ℝ (weightSpace G q 0) + 4 ≤ n := by
  obtain ⟨a,b,_,_,_,_,_,_,ha,hb,_,_,_,_,h₁,h₂⟩ := H.saddle_ranks hx hp hq
  have h₃ := three_ranks h x ha hb
  omega


end Soliton
end AncientKRF
end

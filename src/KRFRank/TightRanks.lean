import KRFRank.ExceptionalBound

/-! # Endpoint multiplicities when the sum of endpoint nullities reaches n − 4 -/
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

variable [ConnectedSpace M] {d z e m : ℕ}



theorem FastSlice.tight_ranks (H : FastSlice h p q r)
    (hd : Module.finrank ℝ (weightSpace G p 0) = 2*d)
    (he : Module.finrank ℝ (weightSpace G q 0) = 2*e) (hm : n = 2*(d+e+2)) :
    Module.finrank ℝ (weightSpace G p r) = 2*(e+1) ∧
    Module.finrank ℝ (weightSpace G q (-r)) = 2*(d+1) ∧
    f q - f p = (n+2:ℝ)*r := by
  obtain ⟨y,hy,hp,hq⟩ := H.interior_critical
  have hl := H.interior_rank hy hp hq
  have hu := H.surplus
  obtain ⟨k,hk⟩ := even_weightSpace h.kahler p r
  have hh : Module.finrank ℝ (weightSpace G p r) = 2*(e+1) := by omega
  have hg : f q - f p = (n+2:ℝ)*r := by
    rw [H.trace_gap,hh,he]
    push_cast
    ring
  refine ⟨hh,?_,hg⟩
  rw [H.trace_gap_top,hd] at hg
  have ht := mul_right_cancel₀ H.pos.ne' hg
  have hh' : (Module.finrank ℝ (weightSpace G q (-r)):ℝ) = 2*(d+1:ℝ) := by
    push_cast at ht
    linarith only [ht]
  exact_mod_cast hh'

theorem FastSlice.tight_middle (H : FastSlice h p q r)
    (hm : Module.finrank ℝ (weightSpace G p 0) + Module.finrank ℝ (weightSpace G q 0) + 4 = n)
    (hx : gradFun G f x = 0) (hp : f p < f x) (hq : f x < f q) :
    Module.finrank ℝ (weightSpace G x 0) = 0 := by
  have := H.three_level_bound hx hp hq
  omega


end Soliton
end AncientKRF
end

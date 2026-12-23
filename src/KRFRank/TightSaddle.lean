import KRFRank.RatioLower

/-! # A strict saddle at equality for the two endpoint nullities -/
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



theorem FastSlice.tight_saddle (H : FastSlice h p q r)
    (hd : Module.finrank ℝ (weightSpace G p 0) = 2*d)
    (he : Module.finrank ℝ (weightSpace G q 0) = 2*e)
    (hm : n = 2*m) (ht : d+e+2 = m) :
    ∃ y a b, ThreeSaddle H y a b d 0 e := by
  obtain ⟨y,hy,hx₁,hx₂,hi⟩ := H.tight_moment hd he hm ht
  have hz := H.tight_middle (by omega) hy hx₁ hx₂
  obtain ⟨a,b,v,u,hv,hv',hu,hu',ha,hb,hw,_,_,_,h₁,h₂⟩ := H.saddle_ranks hy hx₁ hx₂
  have h₃ := three_ranks h y ha hb
  have h₄ : Module.finrank ℝ (weightSpace G y a) = 2*(e+1) := by omega
  have h₅ : Module.finrank ℝ (weightSpace G y b) = 2*(d+1) := by omega
  have hs := three_spectrum (x := y) h ha hb (by omega)
  refine ⟨y,a,b,hy,hx₁,hx₂,ha,hb,hw,⟨v,hv,hv'⟩,⟨u,hu,hu'⟩,by omega,
    hd,hz,he,h₄,h₅,hs,?_,?_⟩
  · rw [three_trace h hy ha hb hs,h₄,h₅]
    push_cast
    ring
  have hcast : (n:ℝ)/2 = m := by rw [hm]; push_cast; ring
  simpa only [hcast,Nat.cast_zero,zero_add,one_mul] using hi



end Soliton
end AncientKRF
end

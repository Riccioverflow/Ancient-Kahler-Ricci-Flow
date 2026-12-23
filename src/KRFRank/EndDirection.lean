import KRFRank.EndStep
import KRFRank.EndTrace

/-! # Multiplicity and trace bounds toward either extreme -/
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


variable [ConnectedSpace M] {z : M}

theorem FastSlice.end_direction (H : FastSlice h p q r)
    (hx : gradFun G f x = 0) (hs : σ ≠ 0) (hl : σ*f x < σ*f z)
    (hz : ∀ y, σ*f y ≤ σ*f z) :
    ∃ (a : ℝ) (v : Tw x), G.inner x v v = 1 ∧ Weight G x v a ∧ 0 < σ*a ∧
      (∀ (w : Tw x) (b : ℝ), w ≠ 0 → Weight G x w b → σ*b ≤ σ*a) ∧
      z ∈ fixedComponent (action h.kahler f (2*Real.pi/|a|)) x ∧
      Module.finrank ℝ (weightSpace G z 0) + 2 ≤ Module.finrank ℝ (weightSpace G x a) ∧
      ((n : ℝ) + Module.finrank ℝ (weightSpace G x a) -
        Module.finrank ℝ (weightSpace G z 0)) * a^2 ≤ a*(f z-f x) := by
  obtain ⟨e,c,he,hc⟩ := weight_basis h.kahler h.positive x
  obtain ⟨i,hi,hu,ht⟩ := signed_extreme h hx hs hl he hc
  have ha := right_ne_zero_of_mul hi.ne'
  have hv := (he i i).trans (ite_eq_left rfl)
  have hz' (y) : c i*f y ≤ c i*f z := by
    apply le_of_mul_le_mul_left _ hi
    linarith only [mul_le_mul_of_nonneg_right (hz y) (sq_nonneg (c i))]
  obtain ⟨hm,hdim,hm'⟩ := H.end_step hx hv (hc i) ha hz' he hc ht
  refine ⟨c i,e i,hv,hc i,hi,?_,hm,?_,?_⟩
  · intro w b hw hb
    obtain ⟨j,rfl⟩ := hb.in_basis hw he hc
    exact hu j
  · obtain ⟨k,hk⟩ := even_weightSpace h.kahler x (c i)
    obtain ⟨l,hL⟩ := even_weightSpace h.kahler z 0
    omega
  obtain ⟨d,b,hd,hb⟩ := weight_basis h.kahler h.positive z
  obtain ⟨ρ,hρ⟩ := hm' d b hd hb
  have hg := matched_trace_bound ha hρ
  rw [Fintype.card_fin,weight_count he hc,weight_count hd hb] at hg
  have h₀ : gradFun G f z = 0 := by
    refine extreme_critical G (p := z) ?_ rfl
    rcases hs.lt_or_gt with hn|hn
    · exact .inl fun w => le_of_mul_le_mul_left (by rw [neg_mul,neg_mul]; exact neg_le_neg (hz w))
        (neg_pos.mpr hn)
    exact .inr fun w => le_of_mul_le_mul_left (hz w) hn
  have hdim' : (Rk : ℝ) = n := by rw [finrank_euclideanSpace_fin]
  rw [← critical_scalar h.normalized h₀,← critical_scalar h.normalized hx,
    weight_trace hd hb,weight_trace he hc,hdim']
  rw [hdim'] at hg
  linarith only [hg]


end Soliton
end AncientKRF
end

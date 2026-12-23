import KRFRank.SignedExtreme
import KRFRank.EndMultiplicity

/-! # Moving a maximal signed weight to a chosen global extreme -/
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

theorem FastSlice.end_step (H : FastSlice h p q r)
    (hx : gradFun G f x = 0) (hv : G.inner x v v = 1)
    (hw : Weight G x v a) (ha : a ≠ 0) (hz : ∀ y, a*f y ≤ a*f z)
    {e : Module.Basis (Fin Rk) ℝ (Tw x)} {c : Fin Rk → ℝ}
    (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (hc : ∀ i, Weight G x (e i) (c i)) (ht : ∀ i, a*c i ≤ a^2) :
    z ∈ fixedComponent (action h.kahler f (2*Real.pi/|a|)) x ∧
    Module.finrank ℝ (weightSpace G z 0) < Module.finrank ℝ (weightSpace G x a) ∧
    ∀ (d : Module.Basis (Fin Rk) ℝ (Tw z)) (b : Fin Rk → ℝ),
      (∀ i j, G.inner z (d i) (d j) = if i = j then 1 else 0) →
      (∀ i, Weight G z (d i) (b i)) →
      ∃ ρ : Equiv.Perm (Fin Rk), ∀ i, a*b (ρ i) < a*c i ∧
        Real.cos ((b (ρ i)-c i)*(2*Real.pi/|a|)) = 1 := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  obtain ⟨y,hy,hy',_,hm⟩ := h.index_step hx hv hw ha he hc
  obtain ⟨d,b,hd,hb⟩ := weight_basis h.kahler h.positive y
  obtain ⟨hi,ρ,hρ⟩ := hm d b hd hb
  have hsign : WeightSign G y (-a) := by
    intro w r hw' hr
    obtain ⟨i,rfl⟩ := hr.in_basis hw' hd hb
    rw [neg_mul]
    exact neg_nonneg.mpr (matched_end_sign ha ht hρ i)
  have hmax (w) : a*f w ≤ a*f y := by
    have hw' := hsign.global_min h.kahler h.positive h.soliton (neg_ne_zero.mpr ha) hy' w
    rwa [neg_mul,neg_mul,neg_le_neg_iff] at hw'
  have hyz := mul_left_cancel₀ ha ((hmax z).antisymm (hz y))
  have hex : (∀ w, f y ≤ f w) ∨ (∀ w, f w ≤ f y) := by
    rcases ha.lt_or_gt with hn|hn
    · exact .inl fun w => le_of_mul_le_mul_left (by rw [neg_mul,neg_mul]; exact neg_le_neg (hmax w))
        (neg_pos.mpr hn)
    exact .inr fun w => le_of_mul_le_mul_left (hmax w) hn
  refine ⟨?_,?_,fun d' b' hd' hb' => ?_⟩
  · unfold fixedComponent
    rw [connectedComponentIn_eq hy]
    exact h.extreme_component hex hyz _
  · have hlt := matched_end_card ha ht hρ hi
    rw [weight_count hd hb,weight_count he hc] at hlt
    rw [H.extreme_rank hex hyz]
    exact hlt
  obtain ⟨τ,hτ⟩ := H.extreme_matching hex hyz hd hb hd' hb'
  exact ⟨ρ.trans τ,fun i => by simpa only [Equiv.trans_apply,hτ] using hρ i⟩


end Soliton
end AncientKRF
end

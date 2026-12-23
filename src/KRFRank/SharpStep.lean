import KRFRank.IndexStep
import KRFRank.LargeStep

/-! # Exclusion of the minimal trace and the even quantization improvement -/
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


theorem StrictShrinker.strict_gap (h : StrictShrinker G J f)
    (hx : gradFun G f x = 0) (hv : G.inner x v v = 1)
    (hw : Weight G x v a) (ha : a ≠ 0) :
    ∃ y ∈ fixedComponent (action h.kahler f (2*Real.pi/|a|)) x,
      gradFun G f y = 0 ∧ a*f x < a*f y ∧ n*a^2 < a*(f y-f x) := by
  obtain ⟨e,c,he,hc⟩ := weight_basis h.kahler h.positive x
  obtain ⟨y,hy,hy',hl,hm⟩ := h.index_step hx hv hw ha he hc
  obtain ⟨d,b,hd,hb⟩ := weight_basis h.kahler h.positive y
  obtain ⟨hi,ρ,hρ⟩ := hm d b hd hb
  have hg : Fintype.card (Fin Rk) * a^2 < a*(∑ i, c i - ∑ j, b j) :=
    lt_of_not_ge fun he => hi.not_ge (translated_index ha ρ ((matched_trace ha ρ hρ).2 he))
  rw [show Fintype.card (Fin Rk) = n by rw [Fintype.card_fin,finrank_euclideanSpace_fin]] at hg
  refine ⟨y,hy,hy',hl,?_⟩
  rw [← critical_scalar h.normalized hy',← critical_scalar h.normalized hx,
    weight_trace hd hb,weight_trace he hc]
  linarith only [hg]

variable [ConnectedSpace M]

theorem StrictShrinker.sharp_step (h : StrictShrinker G J f) (hx : gradFun G f x = 0)
    (hv : G.inner x v v = 1) (hw : Weight G x v a) (ha : a ≠ 0) :
    ∃ (y : M) (k : ℕ), y ∈ fixedComponent (action h.kahler f (2*Real.pi/|a|)) x ∧
      gradFun G f y = 0 ∧ n+2 ≤ 2*k ∧ f y - f x = 2*k*a := by
  obtain ⟨y,hy,hy',hl,hg⟩ := h.strict_gap hx hv hw ha
  have hr := abs_pos.mpr ha
  obtain ⟨l,he⟩ := h.return_trace hr hx hy' hy
  obtain ⟨k,hk⟩ : ∃ k : ℤ, f y - f x = 2*k*a := by
    rcases ha.lt_or_gt with hn|hn
    · rw [abs_of_neg hn] at he
      exact ⟨-l,by rw [Int.cast_neg,he]; ring⟩
    exact ⟨l,by rwa [abs_of_pos hn] at he⟩
  rw [hk,show a*(2*(k:ℝ)*a) = (2*(k:ℝ))*a^2 by ring] at hg
  have hnk : (n:ℝ) < 2*k := by
    by_contra! he'
    exact hg.not_ge (mul_le_mul_of_nonneg_right he' (sq_nonneg _))
  have hn : (n:ℤ) < 2*k := by exact_mod_cast hnk
  have heven : Even Rk := Sphere.even_of_complex (show Eu →ₗ[ℝ] Eu from J x) (h.kahler.square x)
  rw [finrank_euclideanSpace_fin] at heven
  obtain ⟨m,hm⟩ := heven
  lift k to ℕ using (by omega)
  exact ⟨y,k,hy,hy',by omega,by simpa using hk⟩



end Soliton
end AncientKRF
end

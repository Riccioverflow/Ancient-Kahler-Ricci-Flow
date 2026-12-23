import KRFRank.TopExcess
import KRFRank.BottomExcess

/-! # A nonconstant compact strict shrinker has at least four critical values -/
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

variable {H : FastSlice h p q r} {S : ThreeSaddle H x a b d z e}



theorem TopSlow.impossible (D : TopSlow S t) : False := by
  have h₁ := mul_le_mul_of_nonneg_left D.bottom_excess (show (0:ℝ) ≤ d+1 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left D.top_excess (show (0:ℝ) ≤ e+1 by positivity)
  have h₃ := h₁.trans_lt (S.excess.trans_le h₂)
  linarith only [h₃]

theorem FastSlice.not_three (H : FastSlice h p q r)
    (hx : gradFun G f x = 0) (hp : f p < f x) (hq : f x < f q) :
    ∃ y, gradFun G f y = 0 ∧ f p < f y ∧ f y < f q ∧ f y ≠ f x := by
  have heven : Even Rk := Sphere.even_of_complex (show Eu →ₗ[ℝ] Eu from J x) (h.kahler.square x)
  rw [finrank_euclideanSpace_fin] at heven
  obtain ⟨m,hm⟩ := heven
  rw [← two_mul] at hm
  by_contra! hn
  have hl (y) (hy : gradFun G f y = 0) : f y = f p ∨ f y = f x ∨ f y = f q := by
    rcases (H.range y).1.eq_or_lt with h₁|h₁
    · exact Or.inl h₁.symm
    rcases (H.range y).2.eq_or_lt with h₂|h₂
    · exact Or.inr (Or.inr h₂)
    exact Or.inr (Or.inl (hn y hy h₁ h₂))
  obtain ⟨y,a,b,d,z,e,hy,hs⟩ := H.three_saddle hm hx hp hq hl
  rw [← hy] at hl
  obtain ⟨_,ht⟩ := hs.top_slow hl
  exact ht.impossible

theorem FastSlice.four_levels (H : FastSlice h p q r) :
    ∃ x y, gradFun G f x = 0 ∧ gradFun G f y = 0 ∧ f p < f x ∧ f x < f y ∧ f y < f q := by
  obtain ⟨x,hx,hp,hq⟩ := H.interior_critical
  obtain ⟨y,hy,hy₁,hy₂,hne⟩ := H.not_three hx hp hq
  rcases hne.lt_or_gt with hl|hl
  · exact ⟨y,x,hy,hx,hy₁,hl,hq⟩
  exact ⟨x,y,hx,hy,hp,hl,hy₂⟩

theorem StrictShrinker.four_levels (h : StrictShrinker G J f) (hf : ∃ x y, f x ≠ f y) :
    ∃ p x y q, gradFun G f p = 0 ∧ gradFun G f x = 0 ∧ gradFun G f y = 0 ∧
      gradFun G f q = 0 ∧ f p < f x ∧ f x < f y ∧ f y < f q := by
  obtain ⟨p,q,r,H⟩ := h.fast_slice hf
  obtain ⟨x,y,hx,hy,hp,hl,hq⟩ := H.four_levels
  exact ⟨p,x,y,q,H.lower,hx,hy,H.upper,hp,hl,hq⟩



end Soliton
end AncientKRF
end

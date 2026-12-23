import KRFRank.SpectrumGap

/-! # Quantized steps of order at least the complex dimension -/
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

theorem StrictShrinker.large_step (h : StrictShrinker G J f) (hx : gradFun G f x = 0)
    (hv : G.inner x v v = 1) (hw : Weight G x v a) (ha : a ≠ 0) :
    ∃ (y : M) (k : ℕ), y ∈ fixedComponent (action h.kahler f (2*Real.pi/|a|)) x ∧
      gradFun G f y = 0 ∧ n ≤ 2*k ∧ f y - f x = 2*k*a := by
  obtain ⟨y,hy,hy',hl,hg⟩ := h.spectrum_gap hx hv hw ha
  have hr := abs_pos.mpr ha
  obtain ⟨l,he⟩ := h.return_trace hr hx hy' hy
  obtain ⟨k,hk⟩ : ∃ k : ℤ, f y - f x = 2*k*a := by
    rcases ha.lt_or_gt with hn|hn
    · rw [abs_of_neg hn] at he
      exact ⟨-l,by rw [Int.cast_neg,he]; ring⟩
    exact ⟨l,by rwa [abs_of_pos hn] at he⟩
  rw [hk,show a*(2*(k:ℝ)*a) = (2*(k:ℝ))*a^2 by ring] at hg
  have hnk := le_of_mul_le_mul_right hg (sq_pos_of_ne_zero ha)
  have hn : (n:ℤ) ≤ 2*k := by exact_mod_cast hnk
  lift k to ℕ using (by omega)
  exact ⟨y,k,hy,hy',by omega,by simpa using hk⟩

omit [ConnectedSpace M] in
theorem FastSlice.critical_bounds (H : FastSlice h p q r)
    (hx : gradFun G f x = 0) (hv : G.inner x v v = 1) (hw : Weight G x v a) :
    f p ≤ f x + n*a ∧ f x + n*a ≤ f q := by
  rcases lt_trichotomy a 0 with hn|rfl|hn
  · obtain ⟨y,_,_,_,hg⟩ := h.spectrum_gap hx hv hw hn.ne
    have he : f y - f x ≤ n*a := by
      by_contra! hc
      have hh := mul_lt_mul_of_neg_left hc hn
      linarith only [hh,hg]
    have ha := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) hn.le
    constructor <;> linarith only [he,(H.range y).1,(H.range x).2,ha]
  · simpa using H.range x
  obtain ⟨y,_,_,_,hg⟩ := h.spectrum_gap hx hv hw hn.ne'
  have he : n*a ≤ f y - f x := le_of_mul_le_mul_left
    (show a*(n*a) ≤ a*(f y-f x) by linarith only [hg]) hn
  have ha := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hn.le
  constructor <;> linarith only [he,(H.range y).2,(H.range x).1,ha]

end Soliton
end AncientKRF
end

import KRFRank.FourLevels

/-! # A signed sharp step within any fixed component -/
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

/-- A greater value in the fixed component yields a returning direction and
a critical point in the same component at least (n+2) periods up in potential. -/
theorem StrictShrinker.fixed_step (h : StrictShrinker G J f)
    (hr : 0 < r) (hx : gradFun G f x = 0)
    (hq : q ∈ fixedComponent (action h.kahler f (2*Real.pi/r)) x)
    (hl : σ*f x < σ*f q) :
    ∃ (w : Tw x) (a : ℝ) (y : M), G.inner x w w = 1 ∧ Weight G x w a ∧ 0 < σ*a ∧
      r ≤ |a| ∧ Real.cos (a*(2*Real.pi/r)) = 1 ∧
      y ∈ fixedComponent (action h.kahler f (2*Real.pi/r)) x ∧
      gradFun G f y = 0 ∧ σ*f x + |σ| * ((n+2:ℝ)*r) ≤ σ*f y := by
  have hσ : σ ≠ 0 := by intro he; rw [he,zero_mul,zero_mul] at hl; exact lt_irrefl _ hl
  have hh : ¬ReturnSign G x (2*Real.pi/r) (-σ) := by
    intro hh
    have he := hh.bound h (neg_ne_zero.mpr hσ) hx hq
    rw [neg_mul,neg_mul,neg_le_neg_iff] at he
    exact hl.not_ge he
  unfold ReturnSign at hh
  push Not at hh
  obtain ⟨v,a,hv,hw,ht,hpos⟩ := hh
  rw [neg_mul,neg_lt_zero] at hpos
  obtain ⟨b,_,hu⟩ := unit_scale hv G
  have hw' : Weight G x (b • v) a := by rw [Weight,map_smul,hw,smul_comm]
  have ha := right_ne_zero_of_mul hpos.ne'
  have hmin := speed_bound hr ha ht
  have ht' : Real.cos (|a| * (2*Real.pi/r)) = 1 := by
    rcases ha.lt_or_gt with hl'|hl'
    · rwa [abs_of_neg hl',neg_mul,Real.cos_neg]
    rwa [abs_of_pos hl']
  obtain ⟨l,_,he⟩ := turn_of_positive hr (abs_pos.mpr ha) ht'
  obtain ⟨y,k,hy,hy',hk,hg⟩ := h.sharp_step hx hu hw' ha
  refine ⟨_,a,y,hu,hw',hpos,hmin,ht,?_,hy',?_⟩
  · rw [he]
    exact fixed_multiple (action_fixed h.kahler hx _) hy l
  have hn : (n:ℝ)+2 ≤ 2*k := by exact_mod_cast hk
  have hle := mul_le_mul_of_nonneg_left
    (mul_le_mul hn hmin hr.le (by positivity)) (abs_nonneg σ)
  have hmul : |σ| * (2*(k:ℝ)*|a|) = σ*(f y-f x) := by
    rw [hg,mul_left_comm |σ|,mul_left_comm σ,← abs_mul,abs_of_pos hpos]
  rw [hmul,mul_sub] at hle
  linarith only [hle]



end Soliton
end AncientKRF
end

import KRFRank.ReturnSubset

/-! # Distinct returning endpoint weights at a saddle with opposite maximal speeds -/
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

variable {H : FastSlice h p q r} {y : M}
open Newton
variable {c d k l s : ℝ}

variable {z : M}

/-- If both signed directions of maximal absolute speed occur at a saddle,
at least two distinct nonzero speeds return at the corresponding extremum. -/
theorem FastSlice.two_returns (H : FastSlice h p q r)
    (hx : gradFun G f x = 0) (hz : gradFun G f z = 0)
    (ha : a ≠ 0) (hl : a*f x < a*f z) (he : ∀ y, a*f y ≤ a*f z)
    (hp : 0 < Module.finrank ℝ (weightSpace G x a))
    (hm : 0 < Module.finrank ℝ (weightSpace G x (-a)))
    (hb : ∀ w c, w ≠ 0 → Weight G x w c → |c| ≤ |a|) :
    ∃ c d, c ≠ 0 ∧ d ≠ 0 ∧ c ≠ d ∧ 2*|a| ≤ |c| ∧
      0 < Module.finrank ℝ (weightSpace G z c) ∧ 0 < Module.finrank ℝ (weightSpace G z d) ∧
      Real.cos (c*(2*Real.pi/|a|)) = 1 ∧ Real.cos (d*(2*Real.pi/|a|)) = 1 := by
  obtain ⟨e,b,h₁,h₂⟩ := weight_basis h.kahler h.positive x
  have hh (i) : a*b i ≤ a^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul,← sq_abs,sq]
    exact mul_le_mul_of_nonneg_left (hb _ _ (e.ne_zero i) (h₂ i)) (abs_nonneg _)
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank hp
  obtain ⟨h₀,_,hf⟩ := H.end_step hx hv hw ha he h₁ h₂ hh
  obtain ⟨u,hu,hv'⟩ := unit_of_weight_rank hm
  obtain ⟨i,hi⟩ := hv'.in_basis (unit_nonzero hu) h₁ h₂
  obtain ⟨w,c,hw',hc⟩ := weight_basis h.kahler h.positive z
  obtain ⟨ρ,hρ⟩ := hf w c hw' hc
  have hg := spectral_drop ha (hρ i).1 (hρ i).2
  have hret := (Newton.paired_phase (hρ i).2).mp (angle_at_period (abs_pos.mpr ha)
    (.inr (by rw [hi,abs_neg]))).1
  rw [hi] at hg
  have hbound : 2*|a| ≤ |c (ρ i)| := by
    apply le_of_mul_le_mul_left _ (abs_pos.mpr ha)
    rw [← abs_mul,show |a| * (2*|a|) = 2*a^2 by rw [mul_left_comm,← sq,sq_abs]]
    exact le_trans (by linarith only [hg] : 2*a^2 ≤ -(a*c (ρ i))) (neg_le_abs _)
  have hn := abs_pos.mp (lt_of_lt_of_le (by have := abs_pos.mpr ha; positivity) hbound)
  by_contra! hno
  have he' := h.single_return hz hn (abs_pos.mpr ha) hret (by
    intro v d hv hd hd'
    by_contra! hnd
    have hd₀ : 0 < Module.finrank ℝ (weightSpace G z d) := by
      by_contra! hh
      exact hv (weight_zero_of_rank (Nat.eq_zero_of_le_zero hh) v hd)
    exact hno (c (ρ i)) d hn hnd.2 hnd.1.symm hbound
      (weight_rank_pos (by simp [hw']) (hc (ρ i))) hd₀ hret hd')
  have h₃ := he' (fixed_flip (action_fixed h.kahler hx _) h₀)
  obtain ⟨v',b',_,hv₁,hv₂,_,hg',_⟩ := h.fixed_step (abs_pos.mpr hn) hx
    (fixed_flip (action_fixed h.kahler hz _) h₃) hl
  linarith only [hbound,hg',hb v' b' (unit_nonzero hv₁) hv₂,abs_pos.mpr ha]


end Soliton
end AncientKRF
end

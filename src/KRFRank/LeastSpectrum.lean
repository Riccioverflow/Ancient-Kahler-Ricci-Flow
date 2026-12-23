import KRFRank.LeastMatching

/-! # Signs at nondegenerate intermediate levels with one extremum of minimal speeds -/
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

variable {L U : M}

theorem FastSlice.least_spectrum (H : FastSlice h p q r)
    (hL : ∀ z, a*f L ≤ a*f z) (hLa : Module.finrank ℝ (weightSpace G L a) + 2 = n)
    (ht : CriticalPeriod G f |a|) (hx : gradFun G f x = 0)
    (hl : a*f L < a*f x) (hu : a*f x < a*f U)
    (hz : Module.finrank ℝ (weightSpace G x 0) = 0) :
    ∃ s b, s ≠ 0 ∧ 0 < a*b ∧ b ≠ s ∧ Module.finrank ℝ (weightSpace G x s) + 2 = n ∧
      ∃ v, v ≠ 0 ∧ Weight G x v b := by
  have ha := abs_pos.mp ht.1
  obtain ⟨e,c,he,hc⟩ := weight_basis h.kahler h.positive x
  obtain ⟨i,hi,_,hi'⟩ := signed_extreme h hx (neg_ne_zero.mpr ha) (q := L)
    (by simpa using hl) he hc
  obtain ⟨j,hj,_,_⟩ := signed_extreme h hx ha hu he hc
  rw [neg_mul,neg_pos] at hi
  have hn := right_ne_zero_of_mul hi.ne
  have hext (z) : c i * f z ≤ c i * f L := by
    apply le_of_mul_le_mul_left _ (neg_pos.mpr hi)
    linarith only [mul_le_mul_of_nonneg_left (hL z) (sq_nonneg (c i))]
  obtain ⟨_,_,hh⟩ := H.end_step hx (by simp [he] : G.inner x (e i) (e i) = 1)
    (hc i) hn hext he hc hi'
  obtain ⟨u,d,h₁,h₂⟩ := weight_basis h.kahler h.positive L
  obtain ⟨ρ,hρ⟩ := hh u d h₁ h₂
  have hmin (l) : |a| ≤ |c l| := by
    have hne : c l ≠ 0 := by
      intro h₀
      exact e.ne_zero l (weight_zero_of_rank hz _ (by rw [← h₀]; exact hc l))
    exact speed_bound ht.1 hne (ht.2 x hx _ _ (e.ne_zero l) (hc l))
  have hneg : c i * c j < 0 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg a)
    rw [mul_zero]
    convert mul_neg_of_neg_of_pos hi hj using 1
    ring
  have hle : c i * c j ≤ c i * a := by
    have hh' := mul_le_mul_of_nonneg_left (hmin j) (abs_nonneg (c i))
    rw [← abs_mul,← abs_mul,abs_of_neg hneg,abs_of_neg (by rwa [mul_comm] : c i*a < 0)] at hh'
    exact neg_le_neg_iff.mp hh'
  have hcard : 2 ≤ (Finset.univ.filter (fun l => c l = c j)).card := by
    rw [weight_count he hc]
    have hp := weight_rank_pos (by simp [he] : G.inner x (e j) (e j) = 1) (hc j)
    obtain ⟨k,hk⟩ := even_weightSpace h.kahler x (c j)
    omega
  obtain ⟨h₃,h₄⟩ := least_matching ρ hn ha hle hneg ⟨i,rfl⟩ hmin hi' hcard
    (by rw [weight_count h₁ h₂,Fintype.card_fin,finrank_euclideanSpace_fin,hLa]) hρ
  rw [weight_count he hc] at h₃
  have hne : c i ≠ c j := fun e => hi.not_ge (e.symm ▸ hj.le)
  refine ⟨c i,c j,hn,hj,hne.symm,h.other_rank h₃ hne ?_,e j,e.ne_zero j,hc j⟩
  intro v t hv hw hne'
  obtain ⟨l,rfl⟩ := hw.in_basis (unit_nonzero hv) he hc
  exact h₄ l hne'

theorem FastSlice.least_sign (H : FastSlice h p q r) (hn : n = 6)
    (hL : ∀ z, a*f L ≤ a*f z) (hLa : Module.finrank ℝ (weightSpace G L a) + 2 = n)
    (ht : CriticalPeriod G f |a|) (hx : gradFun G f x = 0)
    (hl : a*f L < a*f x) (hu : a*f x < a*f U)
    (hz : Module.finrank ℝ (weightSpace G x 0) = 0) : 0 < a * Newton.coeff G x 3 := by
  obtain ⟨s,b,hs,hb,he,hr,v,hv,hw⟩ := H.least_spectrum hL hLa ht hx hl hu hz
  rw [show 3 = (2:ℕ)+1 by decide,h.weight_product (m := 2) hn
    (show Module.finrank ℝ (weightSpace G x s) = 4 by omega) hv hw he,← mul_assoc]
  exact mul_pos hb (sq_pos_of_ne_zero hs)


end Soliton
end AncientKRF
end

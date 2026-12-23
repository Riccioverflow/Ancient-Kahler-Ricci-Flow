import KRFRank.SixLower

/-! # Bounds and uniqueness at each speed above the minimum -/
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
variable {P Q z : M} {L B : ℝ}

theorem SixEnds.between (E : SixEnds H P Q x σ t L B)
    (hy : gradFun G f y = 0) (hp : σ*f P < σ*f y) (hq : σ*f y < σ*f Q)
    (hc : 0 < Module.finrank ℝ (weightSpace G y c)) :
    -B ≤ σ*c ∧ σ*c ≤ r-L := by
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank hc
  obtain ⟨s,hs,_,hs',_⟩ := E.lower_extreme hy hp hq
  obtain ⟨d,hd,_,hd',_⟩ := E.reverse.lower_extreme hy (by simpa using hq) (by simpa using hp)
  have h₁ := hs' v c (unit_nonzero hv) hw
  have h₂ := hd' v c (unit_nonzero hv) hw
  constructor
  · rcases hs with h|h|h <;> linarith only [h,h₁,E.low,E.order]
  rcases hd with h|h|h <;> linarith only [h,h₂,E.high,E.order]

theorem SixEnds.simple_fast (E : SixEnds H P Q x σ t L B)
    (hs : t < s) (hs' : 0 < Module.finrank ℝ (weightSpace G P (σ*s))) :
    ∀ v c, v ≠ 0 → Weight G P v c → Real.cos (c*(2*Real.pi/s)) = 1 → c = σ*s := by
  have hh : 0 < s := E.saddle.pos.trans hs
  have hp : |σ*s| = s := by rw [abs_mul,E.abs_sign,one_mul,abs_of_pos hh]
  obtain ⟨hz,_,h₁⟩ := E.saddle.one_return hs (by rwa [neg_neg]) E.lower hs'
    (mul_ne_zero E.nonzero hh.ne') (angle_at_period hh (.inr hp)).1
  intro v c hv hc hd
  exact (h₁ v c hv hc hd).resolve_left fun e =>
    hv (weight_zero_of_rank hz v (by rwa [e] at hc))

theorem SixEnds.fast_unique (E : SixEnds H P Q x σ t L B)
    (hs : t < s) (hs' : 0 < Module.finrank ℝ (weightSpace G P (σ*s)))
    (hy : gradFun G f y = 0) (hpy : σ*f P < σ*f y)
    (hm : y ∈ fixedComponent (action h.kahler f (2*Real.pi/s)) P)
    (hz : gradFun G f z = 0) (hpz : σ*f P < σ*f z)
    (hm' : z ∈ fixedComponent (action h.kahler f (2*Real.pi/s)) P) : z = y := by
  have hh : 0 < s := E.saddle.pos.trans hs
  have he : |σ*s| = s := by rw [abs_mul,E.abs_sign,one_mul,abs_of_pos hh]
  exact E.saddle.fast_unique (c := σ*s) (by rwa [he]) (by rwa [he,neg_neg])
    E.lower hs' hy (by rwa [he]) (fun e => hpy.ne (by rw [e]))
    hz (by rwa [he]) (fun e => hpz.ne (by rw [e]))

theorem SixEnds.trade (E : SixEnds H P Q x σ t L B) (hs : t < s)
    (hs' : 0 < Module.finrank ℝ (weightSpace G P (σ*s)))
    (hk : 0 < Module.finrank ℝ (weightSpace G P (σ*k))) :
    ∃ z c, gradFun G f z = 0 ∧ σ*f P < σ*f z ∧
      z ∈ fixedComponent (action h.kahler f (2*Real.pi/s)) P ∧
      Module.finrank ℝ (weightSpace G z 0) = 0 ∧
      Module.finrank ℝ (weightSpace G z (-(σ*s))) = 2 ∧
      0 < Module.finrank ℝ (weightSpace G z (σ*c)) ∧
      c ≤ k-s ∧ Real.cos ((c-k)*(2*Real.pi/s)) = 1 := by
  have hh : 0 < s := E.saddle.pos.trans hs
  have he : |σ*s| = s := by rw [abs_mul,E.abs_sign,one_mul,abs_of_pos hh]
  have hn := mul_ne_zero E.nonzero hh.ne'
  obtain ⟨u,d,hu,hd⟩ := weight_basis h.kahler h.positive P
  obtain ⟨v,hv,hv'⟩ := unit_of_weight_rank hs'
  obtain ⟨z,hm,hz,h₁,h₂⟩ := h.index_step E.lower hv hv' hn hu hd
  have h₃ : σ*f P < σ*f z := by
    apply lt_of_mul_lt_mul_left _ hh.le
    linarith only [h₁]
  obtain ⟨_,h₄,h₅⟩ := E.saddle.opposite_fast (by rwa [he]) (by rwa [he,neg_neg]) E.lower
    hs' hz hm (fun e => h₃.ne (by rw [e]))
  obtain ⟨w,c,hw,hc⟩ := weight_basis h.kahler h.positive z
  obtain ⟨_,ρ,hρ⟩ := h₂ w c hw hc
  obtain ⟨v',hv₀,hv₁⟩ := unit_of_weight_rank hk
  obtain ⟨i,hi⟩ := hv₁.in_basis (unit_nonzero hv₀) hu hd
  have hl := spectral_drop hn (hρ i).1 (hρ i).2
  have hd' := (hρ i).2
  rw [hi] at hl hd'
  rw [he] at hd' hm
  refine ⟨z,σ*c (ρ i),hz,h₃,hm,h₅,h₄,?_,?_,?_⟩
  · rw [E.twice]
    exact weight_rank_pos (by simp [hw]) (hc (ρ i))
  · apply le_of_mul_le_mul_left _ hh
    rcases E.sign with e|e <;> rw [e] at hl ⊢ <;> linarith only [hl]
  rcases E.sign with e|e
  · simpa only [e,one_mul] using hd'
  rw [e,neg_one_mul,show -c (ρ i) - k = -(c (ρ i) - σ*k) by rw [e]; ring,neg_mul,Real.cos_neg]
  exact hd'


end Soliton
end AncientKRF
end

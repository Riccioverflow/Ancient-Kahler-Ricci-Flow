import KRFRank.UniformSlow

/-! # The two directions at a real rank-four saddle and their restrictions on endpoint spectra -/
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


variable {H : FastSlice h p q r}

/-- Interior critical point with just two nonzero complex weight directions. -/
structure RankFourPoint (H : FastSlice h p q r) (x : M) (a b : ℝ) : Prop where
  critical : gradFun G f x = 0
  lower : f p < f x
  upper : f x < f q
  rank : Module.finrank ℝ (weightSpace G x 0) + 4 = n
  pos : 0 < a
  neg : b < 0
  plus : Module.finrank ℝ (weightSpace G x a) = 2
  minus : Module.finrank ℝ (weightSpace G x b) = 2
  spectrum : ∀ w c, w ≠ 0 → Weight G x w c → c = a ∨ c = b ∨ c = 0
  top : q ∈ fixedComponent (action h.kahler f (2*Real.pi/|a|)) x
  bottom : p ∈ fixedComponent (action h.kahler f (2*Real.pi/|b|)) x

theorem FastSlice.rank_four_point (H : FastSlice h p q r)
    (hx : gradFun G f x = 0) (hp : f p < f x) (hq : f x < f q)
    (hz : Module.finrank ℝ (weightSpace G x 0)+4 = n) :
    ∃ a b, RankFourPoint H x a b := by
  obtain ⟨a,b,ha,hb,h₁,h₂,hs,h₃,h₄⟩ := H.two_links hx hp hq hz
  exact ⟨a,b,hx,hp,hq,hz,ha,hb,h₁,h₂,hs,h₃,h₄⟩

theorem RankFourPoint.lower_cap (S : RankFourPoint H x a b)
    (hl : Real.cos (a*(2*Real.pi/|b|)) ≠ 1) :
    ∀ w c, G.inner p w w = 1 → Weight G p w c → c < r → 0 < c →
      Real.cos (c*(2*Real.pi/|b|)) = 1 ∧ (n+2:ℝ)*c ≤ f x-f p := by
  have hs : ReturnSign G x (2*Real.pi/|b|) (-1) := by
    intro w c hw hc hc'
    rw [neg_one_mul,neg_nonneg]
    rcases S.spectrum w c hw hc with e|e|e
    · exact (hl (by rwa [e] at hc')).elim
    · exact e.trans_le S.neg.le
    exact e.le
  have hr := (H.simple_fast S.critical S.lower S.upper S.rank).2.2.1
  have he : q ∈ fixedComponent (action h.kahler f (2*Real.pi/|r|)) p := by
    rw [abs_of_pos H.pos]
    exact H.same
  have hsp (w c) (hw : w ≠ 0) (hc : Weight G x w c) : c = b ∨ c = a ∨ c = 0 :=
    (S.spectrum w c hw hc).elim (fun e => .inr (.inl e))
      (fun h => h.elim Or.inl (fun e => .inr (.inr e)))
  intro w c hu hv hlt hc
  obtain ⟨ht,hg⟩ := h.side_cap S.critical H.lower S.neg.ne H.pos.ne' (by norm_num : (-1:ℝ) ≠ 0)
    S.bottom he (by simpa using S.upper) hs S.plus hsp hr w c hu hv hlt.ne (by simpa using hc)
  exact ⟨ht,by linarith only [hg]⟩

theorem RankFourPoint.upper_cap (S : RankFourPoint H x a b)
    (hl : Real.cos (b*(2*Real.pi/|a|)) ≠ 1) :
    ∀ w c, G.inner q w w = 1 → Weight G q w c → -r < c → c < 0 →
      Real.cos (c*(2*Real.pi/|a|)) = 1 ∧ (n+2:ℝ)*(-c) ≤ f q-f x := by
  have hs : ReturnSign G x (2*Real.pi/|a|) 1 := by
    intro w c hw hc hc'
    rw [one_mul]
    rcases S.spectrum w c hw hc with e|e|e
    · exact S.pos.le.trans_eq e.symm
    · exact (hl (by rwa [e] at hc')).elim
    exact e.ge
  have hr := (H.simple_fast S.critical S.lower S.upper S.rank).2.2.2.1
  have he : p ∈ fixedComponent (action h.kahler f (2*Real.pi/|-r|)) q := by
    rw [abs_neg,abs_of_pos H.pos]
    exact fixed_flip (action_fixed h.kahler H.lower _) H.same
  intro w c hu hv hlt hc
  obtain ⟨ht,hg⟩ := h.side_cap S.critical H.upper S.pos.ne' (neg_ne_zero.mpr H.pos.ne') one_ne_zero
    S.top he (by simpa using S.lower) hs S.minus S.spectrum hr w c hu hv hlt.ne' (by simpa using hc)
  exact ⟨ht,by simpa using hg⟩


end Soliton
end AncientKRF
end

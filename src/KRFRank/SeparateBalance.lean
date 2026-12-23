import KRFRank.TwoEndWeights

/-! # A symmetric pair of extremal speeds at every other interior level -/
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

theorem RankFourPoint.balanced_elsewhere (S : RankFourPoint H x a b) (hn : 6 ≤ n)
    (hl : Real.cos (a*(2*Real.pi/|b|)) ≠ 1)
    (hu : Real.cos (b*(2*Real.pi/|a|)) ≠ 1)
    (hy : gradFun G f y = 0) (hp : f p < f y) (hq : f y < f q) (hxy : f y ≠ f x) :
    ∃ t, 0 < t ∧ (∀ w c, w ≠ 0 → Weight G y w c → -t ≤ c ∧ c ≤ t) ∧
      q ∈ fixedComponent (action h.kahler f (2*Real.pi/t)) y ∧
      p ∈ fixedComponent (action h.kahler f (2*Real.pi/t)) y ∧
      2 ≤ Module.finrank ℝ (weightSpace G y t) ∧
      2 ≤ Module.finrank ℝ (weightSpace G y (-t)) := by
  obtain ⟨t,u,_,_,_,_,_,_,ht,hv,_,hb,h₁,h₂,h₃,h₄⟩ := H.saddle_ranks hy hp hq
  obtain ⟨hw,_,_,hd,he⟩ := S.separate hn hl hu
  obtain ⟨_,_,hr,hr',_⟩ := H.simple_fast S.critical S.lower S.upper S.rank
  have htu : u = -t := by
    by_contra hne
    rcases Ne.lt_or_gt hne with hlt|hlt
    · apply hxy
      have hs : ReturnSign G y (2*Real.pi/|u|) (-1) := by
        intro w c hc hc' hh
        rw [neg_one_mul,neg_nonneg]
        by_contra! hpos
        have hg := speed_bound (abs_pos.mpr hv.ne) hpos.ne' hh
        rw [abs_of_neg hv,abs_of_pos hpos] at hg
        linarith only [hg,hlt,(hb _ _ hc hc').2]
      have h₀ : q ∈ fixedComponent (action h.kahler f (2*Real.pi/|r|)) p := by
        rw [abs_of_pos H.pos]
        exact H.same
      refine h.two_end_level S.critical hy H.lower S.neg.ne S.pos.ne' H.pos.ne'
        (abs_pos.mpr hv.ne) (by linarith only [hw,S.pos]) (by omega) h₀ S.bottom S.top h₂ ?_
        (by simpa using hq) (by simpa using hp) hs
      intro w c hc hc' hh
      rw [neg_one_mul,neg_lt_zero] at hh
      rcases S.spectrum _ _ hc hc' with e|e|e
      · exact e
      · linarith only [hh,e,S.neg]
      linarith only [hh,e]
    apply hxy
    have hs : ReturnSign G y (2*Real.pi/|t|) 1 := by
      intro w c hc hc' hh
      rw [one_mul]
      by_contra! hneg
      have hg := speed_bound (abs_pos.mpr ht.ne') hneg.ne hh
      rw [abs_of_pos ht,abs_of_neg hneg] at hg
      linarith only [hg,hlt,(hb _ _ hc hc').1]
    have h₀ : p ∈ fixedComponent (action h.kahler f (2*Real.pi/|-r|)) q := by
      rw [abs_neg,abs_of_pos H.pos]
      exact fixed_flip (action_fixed h.kahler H.lower _) H.same
    refine h.two_end_level S.critical hy H.upper S.pos.ne' S.neg.ne (neg_ne_zero.mpr H.pos.ne')
      (abs_pos.mpr ht.ne') (by linarith only [hw,S.neg]) (by omega) h₀ S.top S.bottom h₁ ?_
      (by simpa using hp) (by simpa using hq) hs
    intro w c hc hc' hh
    rw [one_mul] at hh
    rcases S.spectrum _ _ hc hc' with e|e|e
    · linarith only [hh,e,S.pos]
    · exact e
    linarith only [hh,e]
  subst u
  rw [abs_of_pos ht] at h₁
  rw [abs_neg,abs_of_pos ht] at h₂
  exact ⟨t,ht,hb,h₁,h₂,by omega,by omega⟩


end Soliton
end AncientKRF
end

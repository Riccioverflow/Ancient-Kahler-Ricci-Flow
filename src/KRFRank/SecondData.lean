import KRFRank.NoSecond

/-! # The three weights at the saddle reached by the larger slow speed -/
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
variable [SigmaCompactSpace M] {S : Finset M}

theorem SixEnds.second_hit (E : SixEnds H P Q x σ t L B) :
    ∃ y, gradFun G f y = 0 ∧ σ*f P < σ*f y ∧ σ*f y < σ*f Q ∧
      y ∈ fixedComponent (action h.kahler f (2*Real.pi/B)) P ∧
      Module.finrank ℝ (weightSpace G y (-(σ*B))) = 2 ∧
      0 < Module.finrank ℝ (weightSpace G y (σ*(L-B))) := by
  obtain ⟨y,c,hy,hp,hm,_,h₁,h₂,h₃,h₄⟩ := E.trade E.large E.first.right E.first.swap.first
  have hq := E.right_strict (y := y) (fun e => E.no_second (e ▸ hm))
  have h₅ := (E.between hy hp hq h₂).1
  rw [E.twice] at h₅
  have hb := E.base.2.2.1
  have ho := E.order
  have hd : c-L < 0 := by linarith only [h₃,hb]
  have hlt : |c-L| < 2*B := by rw [abs_of_neg hd]; linarith only [h₅,ho]
  have he := (small_turn hb hlt h₄).resolve_left hd.ne
  rw [abs_of_neg hd] at he
  exact ⟨y,hy,hp,hq,hm,h₁,by rwa [show L-B = c by linarith only [he]]⟩

omit [SigmaCompactSpace M] in
theorem SixEnds.second_data (E : SixEnds H P Q x σ t L B)
    {y : M} (hy : gradFun G f y = 0) (hp : σ*f P < σ*f y) (hq : σ*f y < σ*f Q)
    (h₁ : Module.finrank ℝ (weightSpace G y (-(σ*B))) = 2)
    (h₂ : 0 < Module.finrank ℝ (weightSpace G y (σ*(L-B)))) :
    ∃ u, (u = t ∨ u = r-B) ∧ Triple G y (-(σ*B)) (σ*(L-B)) (σ*u) ∧
      y ∈ fixedComponent (action h.kahler f (2*Real.pi/u)) Q := by
  obtain ⟨u,hu,h₃,_,hm⟩ := E.reverse.lower_extreme hy (by simpa using hq) (by simpa using hp)
  rw [neg_mul,neg_neg] at h₃
  have hu' : 0 < u := by
    rcases hu with h|h|h <;> linarith only [E.base.1,h,E.high,E.order]
  have hn : σ*(L-B) ≠ -(σ*B) := by
    rw [← mul_neg]
    intro e
    linarith only [mul_left_cancel₀ E.nonzero e,E.base.2.1]
  have hn' : σ*u ≠ -(σ*B) := by
    rw [← mul_neg]
    intro e
    linarith only [mul_left_cancel₀ E.nonzero e,E.base.2.2.1,hu']
  have hnu : σ*u ≠ σ*(L-B) := by
    intro e
    linarith only [mul_left_cancel₀ E.nonzero e,E.order,hu']
  obtain ⟨_,_,_,D⟩ := h.triple E.dim y
  obtain ⟨c,d,D⟩ := D.relabel (by rw [h₁]; decide :
    0 < Module.finrank ℝ (weightSpace G y (-(σ*B))))
  have htr : Triple G y (-(σ*B)) (σ*(L-B)) (σ*u) := by
    rcases D.adjoin hn h₂ with e|e <;> rcases D.adjoin hn' h₃ with g|g
    · exact (hnu (g.trans e.symm)).elim
    · rwa [e,g]
    · rw [e,g]; exact D.flip
    exact (hnu (g.trans e.symm)).elim
  refine ⟨u,?_,htr,hm⟩
  have ht := E.reverse.lower_bound hy h₃ (by rw [neg_mul,E.twice]; exact neg_neg_of_pos hu')
  have hh := E.lower_bound hy (by rw [h₁]; decide :
    0 < Module.finrank ℝ (weightSpace G y (-(σ*B)))) (by
      rw [mul_neg,E.twice]; exact neg_neg_of_pos E.base.2.2.1)
  rw [neg_mul σ (σ*u),E.twice] at ht
  rw [mul_neg σ,E.twice] at hh
  rcases hu with e|e|e
  · exact .inl e
  · exact .inr e
  linarith only [e,hh,ht,E.gap,E.order]


end Soliton
end AncientKRF
end

import KRFRank.NotBoth
import KRFRank.ResidueLimits

/-! # One-sided contributions of points whose descending speed is minimal -/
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
variable {E : SixEnds H P Q x σ t L B} {U V : ℝ} {w : M}

def tailTerm (σ f₀ d : ℝ) := σ * (max (σ*(f₀-3)) 0)^2 / d

theorem tailTerm_zero {d z : ℝ} (h : σ*(z-3) ≤ 0) : tailTerm σ z d = 0 := by
  simp [tailTerm,max_eq_right h]

omit [ConnectedSpace M] [NeZero n] [SigmaCompactSpace M] in
theorem SixEnds.head_zero (E : SixEnds H P Q x σ t L B) :
    tailTerm σ (f P) (coeff G P 3) = 0 :=
  tailTerm_zero (by linarith only [E.signs.1])

omit [ConnectedSpace M] [NeZero n] [SigmaCompactSpace M] in
theorem SixEnds.tail_value (E : SixEnds H P Q x σ t L B) :
    tailTerm σ (f Q) (coeff G Q 3) = -(4 * ((r+(r-B)+(r-L))^2 / (r*(r-B)*(r-L)))) := by
  have hd : coeff G Q 3 = -σ*(r*(r-B)*(r-L)) := by
    rw [E.last.product]
    rcases E.sign with e|e <;> rw [e] <;> ring
  rw [tailTerm,max_eq_left (by linarith only [E.signs.2] : 0 ≤ σ*(f Q-3)),E.last_value,hd,
    neg_mul,div_neg]
  rcases E.sign with e|e
  · rw [e,one_mul,one_mul]; ring
  rw [e,neg_one_mul,neg_one_mul,neg_div_neg_eq]
  ring

omit [ConnectedSpace M] [NeZero n] [SigmaCompactSpace M] in
theorem SecondSaddle.tail_value (Y : SecondSaddle E y U) (hu : U = t) :
    tailTerm σ (f y) (coeff G y 3) = 4*((B+(B-L)-t)^2 / (B*(B-L)*t)) := by
  have hp : 0 < σ*(f y-3) := by rw [Y.value,hu]; linarith only [E.order,E.low]
  rw [tailTerm,max_eq_left hp.le,Y.value,Y.product,hu]
  rcases E.sign with e|e
  · rw [e,one_mul,one_mul]; ring
  rw [e,neg_one_mul,neg_one_mul,neg_div_neg_eq]
  ring

omit [SigmaCompactSpace M] in
theorem SixEnds.tail_sign (E : SixEnds H P Q x σ t L B)
    (hw : gradFun G f w = 0) (hp : w ≠ P) (hq : w ≠ Q)
    (ha : 0 < Module.finrank ℝ (weightSpace G w (-(σ*t)))) :
    0 ≤ tailTerm σ (f w) (coeff G w 3) := by
  rcases le_or_gt (σ*(f w-3)) 0 with h₀|h₀
  · exact (tailTerm_zero h₀).ge
  obtain ⟨u,hu,hr,_,_⟩ := E.reverse.lower_extreme hw
    (by simpa using E.right_strict hq) (by simpa using E.left_strict hp)
  rw [neg_mul,neg_neg] at hr
  have hu' : t ≤ u := by
    rcases hu with e|e|e <;> linarith only [e,E.order,E.high]
  have ht := E.saddle.pos
  have hp' := ht.trans_le hu'
  have hn : σ*u ≠ -(σ*t) := by
    rw [← mul_neg]
    intro e
    linarith only [mul_left_cancel₀ E.nonzero e,hp',ht]
  obtain ⟨_,_,_,D⟩ := h.triple E.dim w
  obtain ⟨c,d,D⟩ := D.relabel ha
  obtain ⟨s,hs⟩ : ∃ s, Triple G w (-(σ*t)) (σ*u) s := by
    rcases D.adjoin hn hr with e|e
    · exact ⟨d,by rwa [e]⟩
    exact ⟨c,by rw [e]; exact D.flip⟩
  rw [hs.value h E.dim hw] at h₀
  rw [tailTerm,hs.product]
  rcases E.sign with e|e
  · rw [e] at h₀ ⊢
    have hd : s < 0 := by linarith only [h₀,hu']
    exact div_nonneg (by positivity) (mul_nonneg_of_nonpos_of_nonpos
      (by simpa using (mul_neg_of_neg_of_pos (neg_neg_of_pos ht) hp').le) hd.le)
  rw [e] at h₀ ⊢
  have hd : 0 < s := by linarith only [h₀,hu']
  simp only [neg_one_mul,neg_neg]
  exact div_nonneg_of_nonpos (neg_nonpos.mpr (sq_nonneg _))
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht.le (neg_nonpos.mpr hp'.le)) hd.le)


end Soliton
end AncientKRF
end

import KRFRank.MiddleTriple

/-! # Locating every saddle that has a unique sign at maximal speed -/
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
variable {D : SixSpectrum H P Q σ a b c d}

structure DirectedSaddle (E : SixAxis H P Q σ) (x : M) (t : ℝ) : Prop where
  side : OneWay E x t
  high : x ≠ Q
  slow : t < r
  opposite : 0 < Module.finrank ℝ (weightSpace G Q (-σ*t))
  bound : ∀ w u, w ≠ 0 → Weight G x w u → |u| ≤ t

variable {E : SixAxis H P Q σ}

theorem SixAxis.directed (E : SixAxis H P Q σ) (hx : gradFun G f x = 0)
    (hp : x ≠ P) (hq : x ≠ Q) (X : DominantWeight G x s)
    (hs : 0 < σ*s) (hr : |s| < r) : DirectedSaddle E x |s| := by
  obtain ⟨Y,he⟩ := E.one_way hx hp hq X hs
  exact ⟨Y,hq,hr,he,X.bound⟩

theorem SixAxis.saddles (E : SixAxis H P Q σ) (hx : gradFun G f x = 0)
    (hp : x ≠ P) (hq : x ≠ Q) :
    (∃ t, SymmetricSaddle G x t) ∨
    (∃ t, DirectedSaddle E x t) ∨ (∃ t, DirectedSaddle E.reverse x t) := by
  obtain ⟨hl,hu⟩ := E.interior hp hq
  rcases H.saddle_cases hx hl hu with h|⟨s,X,hs⟩
  · exact .inl h
  right
  rcases (mul_ne_zero E.nonzero X.ne).lt_or_gt with he|he
  · exact .inr ⟨_,E.reverse.directed hx hq hp X (by rw [neg_mul]; exact neg_pos.mpr he) hs⟩
  exact .inl ⟨_,E.directed hx hp hq X he hs⟩

omit [ConnectedSpace M] [NeZero n] in
theorem DirectedSaddle.candidates (W : DirectedSaddle D.axis x t) : t = c ∨ t = d := by
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank W.opposite
  have hn := neg_ne_zero.mpr D.axis.nonzero
  rcases D.last.mem (unit_nonzero hv) hw with e|e|e
  · exact .inr (mul_left_cancel₀ hn e)
  · exact .inl (mul_left_cancel₀ hn e)
  exact (W.slow.ne (mul_left_cancel₀ hn e)).elim

theorem DirectedSaddle.nonreturn (W : DirectedSaddle E x t)
    (ha : t < b) (hb : 0 < Module.finrank ℝ (weightSpace G Q (-σ*b))) :
    Real.cos (b*(2*Real.pi/t)) ≠ 1 := by
  intro he
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank hb
  have hp := W.side.pos.trans ha
  have hi : σ*(-σ*b) < 0 := by rw [neg_mul,mul_neg,E.twice]; exact neg_lt_zero.mpr hp
  have ht := W.side.sign.speed_ceiling h W.side.pos W.side.critical E.upper W.side.fixed
    (E.gt W.high) (fun u l h₁ h₂ _ => W.bound u l h₁ h₂) (unit_nonzero hv) hw hi
    (by rwa [E.reverse.angle])
  rw [E.reverse.mag,abs_of_pos hp] at ht
  exact ha.not_ge ht

theorem MiddleTriple.catch_small (X : MiddleTriple D x) (W : DirectedSaddle D.axis z c) :
    z = x := by
  have ho : a-b = c-d := by linarith only [D.inner,D.outer]
  have hs : Real.cos ((a-b)*(2*Real.pi/c)) = 1 → 0 ≤ a-b := by
    intro he
    have ht := (angle_at_period D.right (.inr (abs_of_pos D.right))).1
    rw [ho,← neg_sub d c,neg_mul,Real.cos_neg,cos_turn_diff ht] at he
    exact (W.nonreturn D.reverse.mid D.last.first he).elim
  have U := D.axis.forward X.critical X.low X.weights D.bounds.1 D.right D.inner
    (by linarith only [D.mid,D.right]) W.side.avoid hs
  exact U.unique W.side

theorem MiddleTriple.catch_large (Y : MiddleTriple D.reverse y) (W : DirectedSaddle D.axis z d) :
    z = y := by
  have hm : Triple G y (σ*(-a)) (σ*d) (σ*(d-c)) := by
    rw [show σ*(-a) = -σ*a by ring,show σ*d = -σ*(-d) by ring,
      show σ*(d-c) = -σ*(c-d) by ring]
    exact Y.weights.swap
  have U := D.axis.forward Y.critical Y.high hm D.left D.bounds.2.2.1 D.outer
    (by linarith only [D.right]) W.side.avoid (fun _ => sub_nonneg.mpr D.reverse.mid.le)
  exact U.unique W.side


end Soliton
end AncientKRF
end

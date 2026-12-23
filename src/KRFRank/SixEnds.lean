import KRFRank.EndTriples

/-! # The spectra at the two ends in either orientation -/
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

/-- Order of the endpoint data after choosing either sign of the potential. -/
structure SixEnds (H : FastSlice h p q r) (P Q x : M) (σ t L B : ℝ) : Prop where
  dim : n = 6
  saddle : RankFourPoint H x t (-t)
  sign : σ = 1 ∨ σ = -1
  lower : gradFun G f P = 0
  upper : gradFun G f Q = 0
  range : ∀ y, σ*f P ≤ σ*f y ∧ σ*f y ≤ σ*f Q
  gap : σ*f Q - σ*f P = 8*r
  low : t ≤ L
  order : L < B
  high : t ≤ r-B
  first : Triple G P (σ*r) (σ*L) (σ*B)
  last : Triple G Q (-σ*r) (σ*(B-r)) (σ*(L-r))

omit [NeZero n] [ConnectedSpace M] in
theorem SixEnds.reverse (E : SixEnds H P Q x σ t L B) :
    SixEnds H Q P x (-σ) t (r-B) (r-L) := by
  refine ⟨E.dim,E.saddle,?_,E.upper,E.lower,?_,?_,E.high,?_,?_,?_,?_⟩
  · rcases E.sign with h|h <;> simp [h]
  · intro y
    rw [neg_mul,neg_mul,neg_mul,neg_le_neg_iff,neg_le_neg_iff]
    exact ⟨(E.range y).2,(E.range y).1⟩
  · rw [neg_mul,neg_mul,neg_sub_neg]
    exact E.gap
  · linarith only [E.order]
  · linarith only [E.low]
  · rw [show -σ*(r-B) = σ*(B-r) by ring,show -σ*(r-L) = σ*(L-r) by ring]
    exact E.last
  rw [neg_neg,show -σ*(r-L-r) = σ*L by ring,show -σ*(r-B-r) = σ*B by ring]
  exact E.first

omit [NeZero n] [ConnectedSpace M] in
theorem SixEnds.nonzero (E : SixEnds H P Q x σ t L B) : σ ≠ 0 := by
  rcases E.sign with e|e <;> norm_num [e]

omit [NeZero n] [ConnectedSpace M] in
theorem SixEnds.abs_sign (E : SixEnds H P Q x σ t L B) : |σ| = 1 := by
  rcases E.sign with e|e <;> norm_num [e]

omit [NeZero n] [ConnectedSpace M] in
theorem SixEnds.twice (E : SixEnds H P Q x σ t L B) (u : ℝ) : σ*(σ*u) = u := by
  rcases E.sign with e|e <;> simp [e]

omit [NeZero n] [ConnectedSpace M] in
theorem SixEnds.base (E : SixEnds H P Q x σ t L B) :
    0 < t ∧ 0 < L ∧ 0 < B ∧ B < r := by
  have h := E.saddle.pos
  exact ⟨h,h.trans_le E.low,(h.trans_le E.low).trans E.order,by linarith only [h,E.high]⟩

omit [NeZero n] [ConnectedSpace M] in
theorem SixEnds.first_value (E : SixEnds H P Q x σ t L B) :
    σ*(3-f P) = 2*(r+L+B) := by
  rw [E.first.value h E.dim E.lower]
  rcases E.sign with e|e <;> rw [e] <;> ring

omit [NeZero n] [ConnectedSpace M] in
theorem SixEnds.last_value (E : SixEnds H P Q x σ t L B) :
    σ*(f Q-3) = 2*(r+(r-B)+(r-L)) := by
  rw [E.last.value h E.dim E.upper]
  rcases E.sign with e|e <;> rw [e] <;> ring

variable [SigmaCompactSpace M]

theorem RankFourPoint.six_ends (D : RankFourPoint H x a b) (hn : n = 6) :
    ∃ L B, SixEnds H p q x 1 a L B := by
  obtain ⟨L,B,hl,ho,_,hh,hu,hv⟩ := D.end_triples hn
  have hb := (D.middle_six hn).2.2.1
  have hg := (H.simple_fast D.critical D.lower D.upper D.rank).2.2.2.2
  have hn' : (n:ℝ) = 6 := by exact_mod_cast hn
  rw [hn',show (6:ℝ)+2 = 8 by norm_num] at hg
  refine ⟨L,B,hn,by rwa [← hb],.inl rfl,H.lower,H.upper,fun y => ?_,?_,hl,ho,hh,?_,?_⟩
  · simpa using H.range y
  · simpa using hg
  · simpa using hu
  simpa using hv


end Soliton
end AncientKRF
end

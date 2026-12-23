import KRFRank.PinTriple

/-! # The half-speed boundary cannot carry the remaining linear moment -/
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

theorem MiddleTriple.remaining (X : MiddleTriple D x)
    (hy : gradFun G f y = 0) (hp : y ≠ P) (hq : y ≠ Q) (hne : y ≠ x) :
    (∃ t, SymmetricSaddle G y t) ∨ DirectedSaddle D.axis y d ∨ DirectedSaddle D.axis.reverse y a := by
  rcases D.axis.saddles hy hp hq with h|⟨t,W⟩|⟨t,W⟩
  · exact .inl h
  · rcases W.candidates (D := D) with e|e
    · subst t
      exact (hne (X.catch_small W)).elim
    subst t
    exact .inr (.inl W)
  rcases W.candidates (D := D.reverse) with e|e
  · subst t
    exact .inr (.inr W)
  subst t
  exact (hne (X.twice.catch_large (D := D.reverse) W)).elim

variable [SigmaCompactSpace M]

theorem MiddleTriple.residual (X : MiddleTriple D x) :
    ∃ T : Finset M, (∀ y, y ∈ T ↔ gradFun G f y = 0 ∧ y ≠ P ∧ y ≠ Q ∧ y ≠ x) ∧
      ∑ y ∈ T, (3-f y)/coeff G y 3 = 2*(-d+a+(c-d))/(-d*a*(c-d)) := by
  classical
  obtain ⟨S,hS,h₀⟩ := H.linear_six D.axis.dim
  let U := (S.erase P).erase Q
  have hx : x ∈ U := Finset.mem_erase.mpr
    ⟨X.high,Finset.mem_erase.mpr ⟨X.low,(hS x).mpr X.critical⟩⟩
  refine ⟨U.erase x,?_,?_⟩
  · intro y
    simp only [U,Finset.mem_erase,hS]
    tauto
  rw [sum_two ((hS P).mpr D.axis.lower) ((hS Q).mpr D.axis.upper) D.axis.ne,
    ← Finset.add_sum_erase U _ hx,D.axis.term D.axis.lower D.first,
    D.axis.reverse.term D.axis.upper D.last,X.term] at h₀
  exact add_left_cancel (add_left_cancel (h₀.trans
    (canonical_terms D.left D.mid D.right D.outer D.inner).1.symm))

theorem MiddleTriple.no_half (X : MiddleTriple D x) : a ≠ d := by
  intro he
  have hr : r = 2*a := by linarith only [he,D.outer]
  have h₀ : Real.cos (r*(2*Real.pi/a)) = 1 := by rw [hr]; exact double_turn D.left
  obtain ⟨T,hT,h₁⟩ := X.residual
  have h₂ : 2*(-d+a+(c-d))/(-d*a*(c-d)) = -(2/a^2) := by
    have ha := D.left
    have hn : c-a ≠ 0 := sub_ne_zero.mpr (D.reverse.mid.trans_eq he.symm).ne
    rw [← he]
    field_simp
    ring
  rw [h₂] at h₁
  have hn : -(2/a^2) < 0 := neg_lt_zero.mpr (by have := D.left; positivity)
  have hlt (y) (hy : y ∈ T) : (3-f y)/coeff G y 3 < -(2/a^2) := by
    obtain ⟨hy,hp,hq,hne⟩ := (hT _).mp hy
    rcases X.remaining hy hp hq hne with ⟨t,Y⟩|W|W
    · have hl := X.half_excluded he hy hp hq Y
      have ht := Y.pos
      rw [Y.linear H D.axis.dim hy,neg_lt_neg_iff]
      exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith only [hl,ht])
    · exact (W.side.avoid (by rwa [← he])).elim
    exact (W.side.avoid h₀).elim
  by_cases ht : T.Nonempty
  · obtain ⟨y,hy⟩ := ht
    have hle : (T.card:ℝ) ≥ 1 := by exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr (show T.Nonempty from ⟨y,hy⟩))
    have hsum := Finset.sum_lt_sum_of_nonempty (s := T) ⟨y,hy⟩ hlt
    rw [h₁,Finset.sum_const,nsmul_eq_mul] at hsum
    exact hsum.not_ge (by nlinarith only [hle,hn])
  rw [Finset.not_nonempty_iff_eq_empty.mp ht,Finset.sum_empty] at h₁
  exact hn.ne h₁.symm


end Soliton
end AncientKRF
end

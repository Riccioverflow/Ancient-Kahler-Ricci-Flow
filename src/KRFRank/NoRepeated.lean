import KRFRank.Distinguished
import KRFRank.RepeatedCount

/-! # Eliminating repeated extrema by the linear moment and an integer count -/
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

omit [ConnectedSpace M] [NeZero n] [SigmaCompactSpace M] in
theorem SixAxis.term (E : SixAxis H P Q σ) (hx : gradFun G f x = 0)
    (D : Triple G x (σ*a) (σ*b) (σ*c)) :
    (3-f x) / coeff G x 3 = 2*(a+b+c)/(a*b*c) := by
  rw [D.value h E.dim hx,D.product]
  rcases E.sign with e|e <;> rw [e] <;> ring

omit [SigmaCompactSpace M] in
theorem FastSlice.symmetric_term (H : FastSlice h p q r) (hn : n = 6)
    (hx : gradFun G f x = 0) (X : SymmetricSaddle G x t) (ht : CriticalPeriod G f t) :
    (3-f x) / coeff G x 3 = -(2/t^2) := by
  have hp := X.pos
  rcases X.offset hn h hx (H.nondegenerate_six hn hx) ht with ⟨e,d⟩|⟨e,d⟩ <;>
    rw [e,d] <;> field_simp <;> ring

theorem SixAxis.saddle_count (E : SixAxis H P Q σ)
    (hx : gradFun G f x = 0) (hp : x ≠ P) (hq : x ≠ Q)
    (hs : ∀ y, gradFun G f y = 0 → y ≠ P → y ≠ Q → y ≠ x →
      ∃ t, SymmetricSaddle G y t ∧ CriticalPeriod G f t) :
    ∃ (t : ℝ) (N : ℕ), CriticalPeriod G f t ∧
      (N:ℝ)*(2/t^2) = (3-f P)/coeff G P 3 + (3-f Q)/coeff G Q 3 + (3-f x)/coeff G x 3 := by
  classical
  obtain ⟨hl,hu⟩ := E.interior hp hq
  obtain ⟨y,hy,hy₁,hy₂,hy₃⟩ := H.not_three hx hl hu
  obtain ⟨hy',hy''⟩ := E.off hy₁ hy₂
  obtain ⟨t,Y,ht⟩ := hs y hy hy' hy'' (fun e => hy₃ (by rw [e]))
  obtain ⟨S,hS,h₀⟩ := H.linear_six E.dim
  let T := (S.erase P).erase Q
  have hm : x ∈ T := Finset.mem_erase.mpr ⟨hq,Finset.mem_erase.mpr ⟨hp,(hS x).mpr hx⟩⟩
  let F := fun z => (3-f z)/coeff G z 3
  have he : ∑ z ∈ T.erase x, F z = -((T.erase x).card * (2/t^2)) := by
    have hi : ∑ z ∈ T.erase x, F z = ∑ _z ∈ T.erase x, -(2/t^2) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      obtain ⟨hz₃,hz⟩ := Finset.mem_erase.mp hz
      obtain ⟨hz₂,hz⟩ := Finset.mem_erase.mp hz
      obtain ⟨hz₁,hz⟩ := Finset.mem_erase.mp hz
      have hz' := (hS z).mp hz
      obtain ⟨s,Z,hs'⟩ := hs z hz' hz₁ hz₂ hz₃
      have hts := Y.same Z hy hz' ht hs'
      subst s
      exact H.symmetric_term E.dim hz' Z ht
    rw [hi,Finset.sum_const,nsmul_eq_mul,mul_neg]
  change ∑ z ∈ S, F z = 0 at h₀
  rw [sum_two ((hS P).mpr E.lower) ((hS Q).mpr E.upper) E.ne,
    ← Finset.add_sum_erase T F hm,he,← add_assoc,← sub_eq_add_neg] at h₀
  exact ⟨t,(T.erase x).card,ht,(sub_eq_zero.mp h₀).symm⟩

theorem RepeatedEnds.ordered_impossible (D : RepeatedEnds H P Q σ a c) (ho : c < a) : False := by
  obtain ⟨x,s,hx,hp,hq,X,hs,hother⟩ := D.distinguished ho
  obtain ⟨t,N,ht,he⟩ := D.axis.saddle_count hx hp hq hother
  obtain ⟨h₁,h₂⟩ := D.fast ho
  rw [D.axis.term D.axis.lower h₁,D.axis.reverse.term D.axis.upper h₂,
    D.axis.term hx X] at he
  have hco : Real.cos (c*(2*Real.pi/t)) = 1 := by
    obtain ⟨v,hv,hw⟩ := unit_of_weight_rank X.swap.first
    have hh := ht.2 x hx _ _ (unit_nonzero hv) hw
    rwa [D.axis.angle] at hh
  have hl := speed_bound ht.1 D.right.ne' hco
  rw [abs_of_pos D.right] at hl
  have hh : c = t ∨ 2*t ≤ c := by
    rcases le_or_gt (2*t) c with h|h
    · exact .inr h
    have hm := small_turn ht.1 (by rwa [abs_of_pos D.right] : |c| < 2*t) hco
    exact .inl (by simpa only [abs_of_pos D.right] using hm.resolve_left D.right.ne')
  refine repeated_count (N := N) ht.1 hl (r := r) (by linarith only [ho,D.total]) hh ?_
  rw [he]
  exact repeated_terms D.left D.right D.total ho hs

theorem RepeatedEnds.impossible (D : RepeatedEnds H P Q σ a c) : False := by
  rcases D.unequal.lt_or_gt with h|h
  · exact D.reverse.ordered_impossible h
  exact D.ordered_impossible h


end Soliton
end AncientKRF
end

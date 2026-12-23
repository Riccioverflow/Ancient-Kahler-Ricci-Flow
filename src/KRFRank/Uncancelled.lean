import KRFRank.OneWay

/-! # Opposite endpoint spectra cannot be balanced solely by periodic symmetric saddles -/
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

omit [NeZero n] [ConnectedSpace M] [SigmaCompactSpace M] in
theorem SixAxis.ne (E : SixAxis H P Q σ) : P ≠ Q :=
  fun e => E.gap.ne (by rw [e])

omit [NeZero n] [ConnectedSpace M] [SigmaCompactSpace M] in
theorem SixAxis.off (E : SixAxis H P Q σ)
    (hp : f p < f y) (hq : f y < f q) : y ≠ P ∧ y ≠ Q := by
  have h₁ : y ≠ p := fun e => hp.ne (by rw [e])
  have h₂ : y ≠ q := fun e => hq.ne (by rw [e])
  rcases E.order with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
  · exact ⟨h₁,h₂⟩
  exact ⟨h₂,h₁⟩

theorem SixAxis.uncancelled (E : SixAxis H P Q σ)
    (he : 3-f Q = -(3-f P)) (hd : coeff G Q 3 = -(coeff G P 3))
    (hb : ∀ x, gradFun G f x = 0 → x ≠ P → x ≠ Q →
      ∃ t, SymmetricSaddle G x t ∧ CriticalPeriod G f t) : False := by
  classical
  obtain ⟨x,hx,h₁,h₂⟩ := H.interior_critical
  obtain ⟨hp,hq⟩ := E.off h₁ h₂
  obtain ⟨t,X,ht⟩ := hb x hx hp hq
  obtain ⟨S,hS,h₀⟩ := H.strict_correction E.dim t
  have hne : f P ≠ 3 := by
    intro e
    have he' : f P = f Q := by linarith only [he,e]
    exact E.gap.ne (by rw [he'])
  have hp' := (hS P).mpr ⟨E.lower,hne⟩
  have hq' := (hS Q).mpr ⟨E.upper,fun e => hne (by linarith only [he,e])⟩
  let F := fun y => fourthCorrection t (3-f y) (coeff G y 3)
  have hj : F P + F Q = 0 := by
    unfold F fourthCorrection
    rw [he,hd]
    ring
  have hk : ∑ y ∈ (S.erase P).erase Q, F y = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    obtain ⟨hy₂,hy⟩ := Finset.mem_erase.mp hy
    obtain ⟨hy₁,hy⟩ := Finset.mem_erase.mp hy
    obtain ⟨hy,_⟩ := (hS y).mp hy
    obtain ⟨s,Y,hs⟩ := hb y hy hy₁ hy₂
    have eq := X.same Y hx hy ht hs
    subst s
    unfold F fourthCorrection
    rcases Y.offset E.dim h hy (H.nondegenerate_six E.dim hy) ht with ⟨e,_⟩|⟨e,_⟩ <;>
      rw [e] <;> ring
  change ∑ y ∈ S, F y < 0 at h₀
  rw [sum_two hp' hq' E.ne,hj,hk,zero_add] at h₀
  exact lt_irrefl _ h₀

theorem RepeatedEnds.unequal (D : RepeatedEnds H P Q σ a c) : a ≠ c := by
  intro e
  subst c
  have hr : r = 2*a := by linarith only [D.total]
  have ht : Real.cos (r*(2*Real.pi/a)) = 1 := by rw [hr]; exact double_turn D.left
  apply D.axis.uncancelled
  · rcases D.spectra with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
      rw [h₁.value h D.axis.dim D.axis.lower,h₂.value h D.axis.dim D.axis.upper] <;> ring
  · rcases D.spectra with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁.product,h₂.product] <;> ring
  intro x hx hp hq
  rcases D.saddle hx hp hq with h|Y|Y
  · exact h
  · exact (Y.avoid ht).elim
  exact (Y.avoid ht).elim


end Soliton
end AncientKRF
end

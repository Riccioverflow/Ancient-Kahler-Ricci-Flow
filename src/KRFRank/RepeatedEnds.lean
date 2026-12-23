import KRFRank.LargeLaunch

/-! # Unequal complementary slow speeds rule out a repeated slow weight -/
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

structure RepeatedEnds (H : FastSlice h p q r) (P Q : M) (σ a c : ℝ) : Prop where
  axis : SixAxis H P Q σ
  left : 0 < a
  right : 0 < c
  total : a+c = r
  spectra :
    (Triple G P (σ*a) (σ*a) (σ*r) ∧ Triple G Q (-σ*c) (-σ*c) (-σ*r)) ∨
    (Triple G P (σ*a) (σ*r) (σ*r) ∧ Triple G Q (-σ*c) (-σ*r) (-σ*r))

namespace RepeatedEnds

omit [ConnectedSpace M] [NeZero n] in
theorem reverse (D : RepeatedEnds H P Q σ a c) : RepeatedEnds H Q P (-σ) c a := by
  refine ⟨D.axis.reverse,D.right,D.left,by rw [add_comm,D.total],?_⟩
  rw [neg_neg]
  exact D.spectra.imp And.symm And.symm

omit [ConnectedSpace M] [NeZero n] in
theorem low (D : RepeatedEnds H P Q σ a c) :
    0 < Module.finrank ℝ (weightSpace G P (σ*a)) :=
  D.spectra.elim (fun h => h.1.first) (fun h => h.1.first)

omit [ConnectedSpace M] [NeZero n] in
theorem weights (D : RepeatedEnds H P Q σ a c) :
    ∀ w l, w ≠ 0 → Weight G P w l → l = σ*a ∨ l = σ*r := by
  rcases D.spectra with ⟨h,_⟩|⟨h,_⟩
  · exact h.basisValues (P := fun l => l = σ*a ∨ l = σ*r) (.inl rfl) (.inl rfl) (.inr rfl)
  exact h.basisValues (P := fun l => l = σ*a ∨ l = σ*r) (.inl rfl) (.inr rfl) (.inr rfl)

omit [ConnectedSpace M] [NeZero n] in
theorem missing (D : RepeatedEnds H P Q σ a c) (ho : c < a) :
    ¬ 0 < Module.finrank ℝ (weightSpace G Q (σ*(-a))) := by
  intro hr
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank hr
  have hh := D.reverse.weights v _ (unit_nonzero hv) hw
  rw [mul_neg,neg_mul,neg_mul,neg_inj,neg_inj] at hh
  rcases hh with e|e
  · exact ho.ne (mul_left_cancel₀ D.axis.nonzero e.symm)
  have := mul_left_cancel₀ D.axis.nonzero e
  linarith only [this,D.total,D.right]

theorem fast (D : RepeatedEnds H P Q σ a c) (ho : c < a) :
    Triple G P (σ*a) (σ*r) (σ*r) ∧ Triple G Q (-σ*c) (-σ*r) (-σ*r) := by
  refine D.spectra.resolve_left ?_
  rintro ⟨h₁,h₂⟩
  have E := D.axis
  rcases E.large_launch D.left D.right D.total ho (.inl le_rfl) h₁ with
    ⟨_,h₀⟩|⟨x,s,hx,_,_,_,X,h₀⟩
  · exact D.missing ho h₀
  have he : s = -a := by
    rcases h₀ with e|⟨_,e⟩
    · exact ((E.weight_bounds hx X.right).2.2 (by linarith only [e])).elim
    linarith only [e]
  subst s
  have hl : -a ≤ c := by linarith only [D.left,D.right]
  obtain ⟨_,u,v,w,Y,_,hv,hw⟩ := E.arrive D.right hx X.swap hl hl
  have h₃ := (E.weight_bounds E.upper Y.swap.first).1
  have h₄ := (E.weight_bounds E.upper Y.right).1
  have ev : σ*v = -σ*r := by rw [show v = -r by linarith only [h₃,hv.gap,D.total],mul_neg,neg_mul]
  have ew : σ*w = -σ*r := by rw [show w = -r by linarith only [h₄,hw.gap,D.total],mul_neg,neg_mul]
  have hh : -σ*c ≠ -σ*r :=
    fun e => by linarith only [mul_left_cancel₀ (neg_ne_zero.mpr E.nonzero) e,D.left,D.total]
  have hm := h₂.count (-σ*r)
  rw [Y.count,ev,ew,ite_eq_right hh] at hm
  simp only [ite_true] at hm
  omega

end RepeatedEnds


end Soliton
end AncientKRF
end

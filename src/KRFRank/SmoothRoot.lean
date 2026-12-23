import KRFRank.NewtonIntegral

/-! # The order of a factored smooth zero after repeated differentiation -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula

namespace AncientKRF.Soliton.Newton
open TwoPlanes
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {x : M}

local notation "I₁" => 𝓘(ℝ,E)
local notation "Rk" => Module.finrank ℝ E
local notation "V" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; E, V⟯
local notation "SF" => C^∞⟮I₁,M;ℝ⟯
local notation "EndF" => Cₛ^∞⟮I₁; E →L[ℝ] E, (fun y : M => V y →L[ℝ] V y)⟯

variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ,E) x)}
  {d : Fin (Module.finrank ℝ E) → ℝ}

open HomBundle HomBundle.General
local notation "lc" => leviCivitaConnection g
local notation "Dg" => homBundleCovariantDerivativeGen I₁ M E V E V lc lc
variable {u v w : TangentSpace 𝓘(ℝ,E) x}

open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open EntropyRigidity


def SmoothRoot (P : ℝ → ℝ) (a : ℝ) (l : ℕ) : Prop :=
  ∃ Q : ℝ → ℝ, ContDiff ℝ ∞ Q ∧ ∀ t, P t = (t-a)^l * Q t

variable {P Q : ℝ → ℝ} {a : ℝ} {l : ℕ}

theorem SmoothRoot.smooth (h : SmoothRoot P a l) : ContDiff ℝ ∞ P := by
  obtain ⟨R,hR,he⟩ := h
  rw [funext he]
  fun_prop

theorem smoothRoot_zero (hP : ContDiff ℝ ∞ P) (a : ℝ) : SmoothRoot P a 0 :=
  ⟨P,hP,fun t => by rw [pow_zero,one_mul]⟩

theorem SmoothRoot.mul (h : SmoothRoot P a l) (hQ : ContDiff ℝ ∞ Q) :
    SmoothRoot (fun t => P t * Q t) a l := by
  obtain ⟨R,hR,he⟩ := h
  exact ⟨_,hR.mul hQ,fun t => by simp only [he,mul_assoc]⟩

theorem SmoothRoot.derivative (h : SmoothRoot P a l) :
    SmoothRoot (deriv P) a (l-1) := by
  cases l with
  | zero => exact smoothRoot_zero (contDiff_infty_iff_deriv.mp h.smooth).2 a
  | succ l =>
    obtain ⟨R,hR,he⟩ := h
    let Q := fun t => ((l:ℝ)+1)*R t + (t-a)*deriv R t
    have hQ : ContDiff ℝ ∞ Q := by
      have hd := (contDiff_infty_iff_deriv.mp hR).2
      unfold Q
      fun_prop
    refine ⟨Q,hQ,fun t => ?_⟩
    have hp := (((hasDerivAt_id' t).sub_const a).pow (l+1)).mul
      (hR.differentiable (by simp) t).hasDerivAt
    rw [funext he]
    change deriv (((fun x => x-a) ^ (l+1)) * R) t = _
    rw [hp.deriv]
    simp only [Q,Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    ring

theorem SmoothRoot.iter (h : SmoothRoot P a l) (i : ℕ) :
    SmoothRoot (iteratedDeriv i P) a (l-i) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [iteratedDeriv_succ,← Nat.sub_sub]
    exact ih.derivative

end AncientKRF.Soliton.Newton
end

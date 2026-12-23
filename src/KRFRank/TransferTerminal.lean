import KRFRank.ChartDifferential
import KRFRank.SlowTransport

/-! # Pulling a terminal subspace back to the initial tangent space -/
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

namespace AncientKRF.Soliton.Hamiltonian
open TwoPlanes Newton Sphere.Dolbeault
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {x : M}

local notation "I₁" => 𝓘(ℝ,E)
local notation "Rk" => Module.finrank ℝ E
local notation "V" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; E, V⟯
local notation "SF" => C^∞⟮I₁,M;ℝ⟯
local notation "EndF" => Cₛ^∞⟮I₁; E →L[ℝ] E, (fun y : M => V y →L[ℝ] V y)⟯


open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable [CompleteSpace E] [CompactSpace M]
variable {s t a b : ℝ} {v : TangentSpace 𝓘(ℝ,E) x}

open EntropyRigidity

open Band.Window Frankel
variable {f₁ f₂ : C^∞⟮𝓘(ℝ,E),M;ℝ⟯} {c d : ℝ}

variable {n k : ℕ} {C : ℝ} {φ : E → M} {R : E → E} {z : ℕ → E}

def flowLinear (g : SmoothRiemannianMetric I₁ M) (f : SF) (y : M) (j : ℕ) : V y ≃ₗ[ℝ] E :=
  ((riseMap g f j).mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv

theorem flowLinear_succ (g : SmoothRiemannianMetric I₁ M) (f : SF)
    (y : M) (j : ℕ) (v : V y) :
    flowLinear g f y (j+1) v = stepLinear g f (rise g f j y) (flowLinear g f y j v) := by
  change (mfderiv I₁ I₁ (rise g f (j+1 : ℕ)) y v : E) = _
  rw [Nat.cast_add,Nat.cast_one,rise_add,mfderiv_comp_apply _
    ((rise_smooth g f 1).mdifferentiableAt (by decide))
    ((rise_smooth g f j).mdifferentiableAt (by decide))]
  rfl

theorem transfer_terminal (y : M) (he : ∀ i ≤ n, φ (z i) = rise g f i y)
    (hc : ∀ i ≤ n, Comparable g (φ (z i)) (chartLinear φ (z i)) C)
    (hh : ∀ i < n, StepRelation g f φ R (z i))
    (hz : ∀ i < n, z (i+1) = R (z i))
    (hb : Band.BoundedEnd (fderiv ℝ R) z n k C) :
    SlowSpace g f k (C*((2*C ^ 2)^2*C)) n y := by
  have hC := one_pos.trans_le (hc n le_rfl).one
  have hA : ∀ i : ℕ, ∃ A : V y ≃ₗ[ℝ] E,
      i ≤ n → ∀ v : V y, chartLinear φ (z i) (A v) = flowLinear g f y i v := by
    intro i
    by_cases hi : i ≤ n
    · let T := LinearEquiv.ofBijective (chartLinear φ (z i)).toLinearMap (hc i hi).bijective
      exact ⟨(flowLinear g f y i).trans T.symm,fun _ v => T.apply_symm_apply _⟩
    exact ⟨flowLinear g f y i,fun h => (hi h).elim⟩
  choose A hA using hA
  have hq (i : ℕ) (hi : i ≤ n) (v : V y) :
      ‖A i v‖^2 ≤ C * expansion g f y v i ∧ expansion g f y v i ≤ C * ‖A i v‖^2 := by
    have hh := hc i hi
    rw [he i hi] at hh
    have hl := hh.lower (A i v)
    have hu := hh.upper (A i v)
    rw [hA i hi] at hl hu
    exact ⟨hl,hu⟩
  have hstep (v : V y) (i : ℕ) (hi : i < n) :
      A (i+1) v = fderiv ℝ R (z i) (A i v) := by
    apply (hc (i+1) hi).bijective.1
    rw [hA _ hi,flowLinear_succ,hz i hi,hh i hi,hA i hi.le,he i hi.le]
  obtain ⟨U,hU,hu⟩ := hb
  refine ⟨U.map (A n).symm.toLinearMap,hU.ge.trans_eq ((A n).symm.submoduleMap U).finrank_eq,?_⟩
  rintro v ⟨w,hw,hv⟩
  have hend : A n v ∈ U := by
    rw [← hv]
    exact ((A n).apply_symm_apply w).symm ▸ hw
  have hu' := hu (fun i => A i v) (hstep v) hend
  have h₀ := (hq 0 (Nat.zero_le n) v).1
  rw [Nat.cast_zero,expansion_zero] at h₀
  have hs := pow_le_pow_left₀ (norm_nonneg _) hu' 2
  rw [mul_pow] at hs
  refine (hq n le_rfl v).2.trans ((mul_le_mul_of_nonneg_left
    (hs.trans (mul_le_mul_of_nonneg_left h₀ (sq_nonneg _))) hC.le).trans_eq ?_)
  ring


end AncientKRF.Soliton.Hamiltonian
end

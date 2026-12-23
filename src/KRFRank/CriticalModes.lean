import KRFRank.HamRays
import KRFRank.SignedHamiltonian
import KRFRank.HolTraceGeneral

/-! # Left eigenvectors of the time-one differential and the nonpositive final subspace -/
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
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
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

variable {k : ℕ}

omit [CompleteSpace E] [CompactSpace M] in
theorem orth_of_ne {w : V x} (hv : Eigen g f x v a) (hw : Eigen g f x w b)
    (hne : a ≠ b) : g.inner x v w = 0 := by
  have hh := symmetric g f x v w
  rw [hv,hw,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul] at hh
  exact (mul_eq_zero.mp (show (a-b) * g.inner x v w = 0 by linarith only [hh])).resolve_left
    (sub_ne_zero.mpr hne)

omit [CompleteSpace E] [CompactSpace M] in
theorem NonpositiveFrame.final_space (h : NonpositiveFrame g f x k) :
    ∃ U : Submodule ℝ (V x), Module.finrank ℝ U = k ∧
      ∀ w ∈ U, ∀ (v : V x) (a : ℝ), Eigen g f x v a → 0 < a → g.inner x v w = 0 := by
  obtain ⟨e,he,hd⟩ := h
  have hi : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hh := congrArg (g.inner x (e i)) hc
    simpa [map_sum,map_smul,smul_eq_mul,he] using hh
  refine ⟨Submodule.span ℝ (Set.range e),by rw [finrank_span_eq_card hi,Fintype.card_fin],
    fun w hw v a hv ha => ?_⟩
  have hle : Submodule.span ℝ (Set.range e) ≤ LinearMap.ker (g.inner x v).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    obtain ⟨b,hb,hb'⟩ := hd i
    exact orth_of_ne hv hb (hb'.trans_lt ha).ne'
  exact hle hw

def stepLinear (g : SmoothRiemannianMetric I₁ M) (f : SF) (x : M) : V x →L[ℝ] V x :=
  (mfderiv I₁ I₁ (rise g f 1) x : E →L[ℝ] E)

theorem mode_eq (hx : gradFun g f x = 0) (hv : Eigen g f x v a) (w : V x) :
    g.inner x v (stepLinear g f x w) = Real.exp a * g.inner x v w := by
  obtain ⟨e,d,he,hd⟩ := eigenbasis g f x
  have hi (j : Fin Rk) : g.inner x v (stepLinear g f x (e j)) =
      Real.exp a * g.inner x v (e j) := by
    have h : stepLinear g f x (e j) = Real.exp (d j) • e j := by
      have hh := (hd j).multiplier hx 1
      rw [mul_one] at hh
      exact hh
    rw [h,map_smul,smul_eq_mul]
    by_cases ha : a = d j
    · rw [ha]
    rw [orth_of_ne hv (hd j) ha,mul_zero,mul_zero]
  rw [← orth_coordinates e he w]
  simp only [map_sum,map_smul,smul_eq_mul,hi,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)


end AncientKRF.Soliton.Hamiltonian
end

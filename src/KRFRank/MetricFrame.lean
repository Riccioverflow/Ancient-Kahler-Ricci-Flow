import KRFRank.CriticalModes
import KRFRank.DerivativeControl

/-! # Metric comparison and the dual eigenbasis tests -/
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

open Function
variable {A L : E →L[ℝ] E} {C : ℝ} {k : ℕ}

structure Comparable (g : SmoothRiemannianMetric I₁ M) (x : M)
    (A : E →L[ℝ] E) (C : ℝ) : Prop where
  one : 1 ≤ C
  rank : (Rk:ℝ) ≤ C
  lower : ∀ v, ‖v‖^2 ≤ C * g.inner x (A v) (A v)
  upper : ∀ v, g.inner x (A v) (A v) ≤ C * ‖v‖^2

omit [T2Space M] [CompleteSpace E] [CompactSpace M] in
theorem Comparable.bijective (h : Comparable g x A C) : Bijective A := by
  suffices hi : Injective A from ⟨hi,(LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hi⟩
  intro v w he
  have ht := h.lower (v-w)
  rw [map_sub,he,sub_self,map_zero,mul_zero] at ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (ht.antisymm (sq_nonneg _))))

variable [NeZero (Module.finrank ℝ E)]

omit [FiniteDimensional ℝ E] [T2Space M] [CompleteSpace E] [CompactSpace M] in
theorem Comparable.component (h : Comparable g x A C)
    {e : Module.Basis (Fin Rk) ℝ (V x)}
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) (y : E) :
    ∃ i, ‖y‖ ≤ C * |g.inner x (e i) (A y)| ∧
      ∀ w, |g.inner x (e i) (A w)| ≤ C * ‖w‖ := by
  have hc := one_pos.trans_le h.one
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => g.inner x (e j) (A y) ^ 2) Finset.univ_nonempty
  refine ⟨i,?_,?_⟩
  · have hu : g.inner x (A y) (A y) ≤ (Rk:ℝ) * g.inner x (e i) (A y)^2 := by
      rw [← parseval_frame he]
      exact (Finset.sum_le_sum hi).trans_eq (by simp)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_abs]
    exact (h.lower y).trans ((mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_right h.rank (sq_nonneg _))) hc.le).trans_eq (by ring))
  intro w
  have ht : g.inner x (e i) (A w)^2 ≤ g.inner x (A w) (A w) := by
    rw [← parseval_frame he]
    exact Finset.single_le_sum (f := fun j => g.inner x (e j) (A w) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  exact ht.trans ((h.upper w).trans (mul_le_mul_of_nonneg_right
    (show C ≤ C ^ 2 by nlinarith only [h.one]) (sq_nonneg _)))


end AncientKRF.Soliton.Hamiltonian
end

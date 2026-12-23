import KRFRank.RiseSize
import KRFRank.SampledRise

/-! # One unit of ascent controls the squared gradient -/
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

theorem expansion_grad (g : SmoothRiemannianMetric I₁ M) (f : SF) (x : M) (t : ℝ) :
    expansion g f x (gradFun g f x) t = gradSq g f (rise g f t x) := by
  have he : mfderiv I₁ I₁ (rise g f t) x (gradFun g f x) = gradFun g f (rise g f t x) :=
    fieldFlow_generator g (gradG g f) t x
  rw [expansion,he]
  rfl

theorem rise_increment (g : SmoothRiemannianMetric I₁ M) (f : SF) :
    ∃ A : ℝ, 0 < A ∧ ∀ x, gradSq g f x ≤ A * (f (rise g f 1 x) - f x) := by
  obtain ⟨K,hK,h⟩ := rise_size g f
  refine ⟨Real.exp K,Real.exp_pos _,fun x => ?_⟩
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun s => f (rise g f s x))
    (fun s => gradSq g f (rise g f s x)) (show (0:ℝ) < 1 by exact one_pos)
    (f.contMDiff.continuous.comp (orbit_smooth g f x).continuous).continuousOn
    (fun s _ => rise_deriv g f x s)
  simp only [rise_zero,id_eq,sub_zero,div_one] at he
  have hh := (h x (gradFun g f x) t ht.1.le).1
  rw [expansion_grad] at hh
  rw [← he]
  exact hh.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right hK.le ht.2.le)) (gradSq_nonneg _ _ _))

theorem fixed_of_equal {d : ℝ}
    (he : (sample g f d).level 1 x = (sample g f d).height x) :
    gradFun g f x = 0 := by
  obtain ⟨A,_,ha⟩ := rise_increment g f
  have hh := ha x
  rw [← sample_step g f d,he,sub_self,mul_zero] at hh
  by_contra hn
  exact (g.pos _ _ hn).not_ge hh

theorem step_separates (g : SmoothRiemannianMetric I₁ M) (f : SF) (d : ℝ)
    {x : M} (h : (sample g f d).level 1 x = (sample g f d).height x) :
    (sample g f d).atTime 1 x = x := sample_fixed (fixed_of_equal h) _


end AncientKRF.Soliton.Hamiltonian
end

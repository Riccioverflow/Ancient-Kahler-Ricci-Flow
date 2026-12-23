import KRFRank.GradientRise

/-! # Integrals of the height along the positive gradient flow -/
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

def cost (g : SmoothRiemannianMetric I₁ M) (f : SF) (d a b : ℝ) (x : M) : ℝ :=
  ∫ t in a..b, f (rise g f t x) - d

theorem rise_mono (g : SmoothRiemannianMetric I₁ M) (f : SF) (x : M) :
    Monotone (fun t => f (rise g f t x)) := by
  apply monotone_of_deriv_nonneg (fun t => (rise_deriv g f x t).differentiableAt)
  intro t
  rw [(rise_deriv g f x t).deriv]
  exact gradSq_nonneg _ _ _

theorem cost_cont (g : SmoothRiemannianMetric I₁ M) (f : SF) (d a b : ℝ) :
    Continuous (cost g f d a b) := by
  have ht := (f.contMDiff.continuous.comp
    ((rise_regular g f).continuous.comp (continuous_snd.prodMk continuous_fst))).sub
      (continuous_const (y := d))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x : M => fun t : ℝ => f (rise g f t x) - d) ht a b

theorem cost_adjacent (g : SmoothRiemannianMetric I₁ M) (f : SF) (d a b c : ℝ) (x : M) :
    cost g f d a b x + cost g f d b c x = cost g f d a c x := by
  have ht : Continuous (fun t => f (rise g f t x) - d) :=
    (f.contMDiff.continuous.comp (orbit_smooth g f x).continuous).sub continuous_const
  exact intervalIntegral.integral_add_adjacent_intervals
    (ht.intervalIntegrable _ _) (ht.intervalIntegrable _ _)

theorem cost_translate (g : SmoothRiemannianMetric I₁ M) (f : SF) (d a b : ℝ) (x : M) :
    cost g f d a (a+b) x = cost g f d 0 b (rise g f a x) := by
  have h := intervalIntegral.integral_comp_add_left (fun t => f (rise g f t x) - d)
    a (a := 0) (b := b)
  simp only [add_zero] at h
  unfold cost
  rw [← h]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [rise_add,Function.comp_apply]

theorem cost_bounds (g : SmoothRiemannianMetric I₁ M) (f : SF) (d : ℝ)
    (hab : a ≤ b) (x : M) :
    (b-a) * (f (rise g f a x) - d) ≤ cost g f d a b x ∧
    cost g f d a b x ≤ (b-a) * (f (rise g f b x) - d) := by
  have ht : Continuous (fun t => f (rise g f t x) - d) :=
    (f.contMDiff.continuous.comp (orbit_smooth g f x).continuous).sub continuous_const
  have hi := ht.intervalIntegrable a b (μ := MeasureTheory.volume)
  unfold cost
  constructor
  · simpa only [intervalIntegral.integral_const,smul_eq_mul] using
      intervalIntegral.integral_mono_on hab intervalIntegrable_const hi
        (fun t ht => sub_le_sub (rise_mono g f x ht.1) (le_refl d))
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using
    intervalIntegral.integral_mono_on hab hi intervalIntegrable_const
      (fun t ht => sub_le_sub (rise_mono g f x ht.2) (le_refl d))


end AncientKRF.Soliton.Hamiltonian
end

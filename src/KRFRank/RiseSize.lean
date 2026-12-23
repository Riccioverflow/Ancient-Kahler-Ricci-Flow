import KRFRank.GradientRise

/-! # Uniform tangent growth and decay along the gradient flow -/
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

theorem exp_lower {p q : ℝ → ℝ} {K t : ℝ}
    (hd : ∀ s, HasDerivAt p (q s) s) (h : ∀ s, 0 ≤ K * p s + q s) (ht : 0 ≤ t) :
    p 0 ≤ Real.exp (K*t) * p t := by
  let a := fun s => Real.exp (K*s) * p s
  have hh (s : ℝ) : HasDerivAt a (Real.exp (K*s) * (K * p s + q s)) s := by
    refine HasDerivAt.congr_deriv ((((hasDerivAt_id' s).const_mul K).exp).mul (hd s)) ?_
    ring
  have hm : Monotone a := by
    refine monotone_of_deriv_nonneg (fun s => (hh s).differentiableAt) (fun s => ?_)
    rw [(hh s).deriv]
    exact mul_nonneg (Real.exp_pos _).le (h s)
  simpa only [a,mul_zero,Real.exp_zero,one_mul] using hm ht

theorem exp_upper {p q : ℝ → ℝ} {K t : ℝ}
    (hd : ∀ s, HasDerivAt p (q s) s) (h : ∀ s, q s ≤ K * p s) (ht : 0 ≤ t) :
    p t ≤ Real.exp (K*t) * p 0 := by
  have he (s : ℝ) : 0 ≤ -K * (-p s) + -q s := by linarith only [h s]
  have hh := exp_lower (p := fun s => -p s) (q := fun s => -q s)
    (fun s => (hd s).neg) he ht
  rw [neg_mul,Real.exp_neg,mul_neg,neg_le_neg_iff] at hh
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp hh

theorem rise_size (g : SmoothRiemannianMetric I₁ M) (f : SF) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : M) (v : V x) (t : ℝ), 0 ≤ t →
      g.inner x v v ≤ Real.exp (K*t) * expansion g f x v t ∧
      expansion g f x v t ≤ Real.exp (K*t) * g.inner x v v := by
  obtain ⟨A,hA⟩ := strain_bound g (gradG g f)
  let K := max 1 A
  refine ⟨K,lt_of_lt_of_le one_pos (le_max_left _ _),fun x v t ht => ?_⟩
  let U := fun s => mfderiv I₁ I₁ (rise g f s) x v
  let q := fun s => 2 * hessFun g f (rise g f s x) (U s) (U s)
  have hd : ∀ s, HasDerivAt (expansion g f x v) (q s) s := expansion_deriv g f x v
  have hb (s : ℝ) : |q s| ≤ K * expansion g f x v s := by
    have hn : 0 ≤ g.inner (rise g f s x) (U s) (U s) := by
      by_cases hx : U s = 0
      · simp [hx]
      exact (g.pos _ _ hx).le
    unfold q
    rw [← inner_hess]
    exact (hA _ (U s)).trans (mul_le_mul_of_nonneg_right (le_max_right 1 A) hn)
  have hl := exp_lower (K := K) hd (fun s => by linarith only [(abs_le.mp (hb s)).1]) ht
  have hu := exp_upper hd (fun s => (abs_le.mp (hb s)).2) ht
  simpa only [expansion_zero] using And.intro hl hu


end AncientKRF.Soliton.Hamiltonian
end

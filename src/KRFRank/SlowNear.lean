import KRFRank.SlowTransport
import KRFRank.CriticalWindow

/-! # From local tangent bounds to admissible terminal differentials -/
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

variable {k : ℕ} {S : Set M}

/-- On finite orbit segments entirely contained in one neighborhood of S,
the k smallest singular values have an upper bound independent of the time. -/
def SlowNear (g : SmoothRiemannianMetric I₁ M) (f : SF) (k : ℕ) (S : Set M) : Prop :=
  ∃ U : Set M, IsOpen U ∧ S ⊆ U ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (x : M) (n : ℕ), (∀ j : ℕ, j ≤ n → rise g f j x ∈ U) → SlowSpace g f k C n x

theorem SlowNear.window (h : SlowNear g f k S) (hs : CriticalSubset g f S d k)
    (hc : Controlled g f) :
    ∃ W : Band.Window (sample g f d),
      (∀ x ∈ W.safe, (sample g f d).height x = 0 → x ∈ S) ∧
      ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (x : M) (n : ℕ), W.trapped n (rise g f m x) →
        SlowSpace g f k C (↑m + ↑(n+1:ℕ)) x := by
  obtain ⟨U,ho,hu,B,hB,hb⟩ := h
  obtain ⟨W,hw,hw'⟩ := hs.window hc ho hu
  obtain ⟨K,_,hk⟩ := rise_size g f
  refine ⟨W,hw',fun m => ⟨(Real.exp (K*1) * B) * Real.exp (K*m),by positivity,
    fun x n ht => ?_⟩⟩
  have h₁ := hb (rise g f m x) n (fun j hj => hw (ht j hj).1)
  have h₂ := h₁.after (Real.exp_pos (K*1)).le (s := 1) (fun y v => (hk y v 1 zero_le_one).2)
  rw [Nat.cast_add,Nat.cast_one]
  exact h₂.before (by positivity) (fun v => (hk x v m (Nat.cast_nonneg _)).2)


end AncientKRF.Soliton.Hamiltonian
end

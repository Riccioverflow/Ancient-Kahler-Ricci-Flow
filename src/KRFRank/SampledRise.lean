import KRFRank.FlowCost
import KRFRank.HeightOrbit

/-! # Integer samples of the gradient flow with the exact integral cost -/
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

def sample (g : SmoothRiemannianMetric I₁ M) (f : SF) (d : ℝ) : Band.Orbit M where
  atTime n := rise g f n
  height x := f x - d
  price n := cost g f d 0 n
  start := by simp
  shift i j := by rw [Nat.cast_add,rise_add]
  add i j x := by
    rw [Nat.cast_add,← cost_adjacent g f d 0 i (i+j) x,cost_translate]
  mono x _ _ h := sub_le_sub (rise_mono g f x (Nat.cast_le.mpr h)) (le_refl _)
  lower n x := by
    simpa only [sub_zero,rise_zero,id_eq] using (cost_bounds g f d (Nat.cast_nonneg n) x).1
  upper n x := by
    simpa only [sub_zero] using (cost_bounds g f d (Nat.cast_nonneg n) x).2
  map_cont n := (rise_smooth g f n).continuous
  value_cont := f.contMDiff.continuous.sub continuous_const
  cost_cont n := cost_cont g f d 0 n

theorem rise_fixed (hx : gradFun g f x = 0) (s : ℝ) : rise g f s x = x :=
  Orbit.fixed (complete_field (gradG g f)) hx s

theorem sample_fixed {c : ℝ} (hx : gradFun g f x = 0) (n : ℕ) :
    (sample g f c).atTime n x = x := rise_fixed hx n

theorem sample_step (g : SmoothRiemannianMetric I₁ M) (f : SF) (d : ℝ) (x : M) :
    (sample g f d).level 1 x - (sample g f d).height x = f (rise g f 1 x) - f x := by
  simp [Band.Orbit.level,sample]


end AncientKRF.Soliton.Hamiltonian
end

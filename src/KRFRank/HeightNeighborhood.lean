import KRFRank.CriticalWindow
import KRFRank.HeightDecay

/-! # One decay rate on arbitrarily thin neighborhoods of a compact critical set -/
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

variable {S : Set M} {d : ℝ} {k : ℕ}

def altitude (g : SmoothRiemannianMetric I₁ M) (f : SF) (d : ℝ) (y : M) (j : ℕ) :=
  f (rise g f j y) - d

theorem rise_succ (g : SmoothRiemannianMetric I₁ M) (f : SF) (y : M) (j : ℕ) :
    rise g f (j+1 : ℕ) y = rise g f 1 (rise g f j y) := by
  rw [Nat.cast_add,Nat.cast_one,rise_add]
  rfl

theorem CriticalSubset.decay (h : CriticalSubset g f S d k) (hc : Controlled g f) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ δ : ℝ, 0 < δ →
      ∃ U : Set M, IsOpen U ∧ S ⊆ U ∧
      (∀ y ∈ U, |f y - d| ≤ δ^2) ∧
      ∀ (y : M) (j : ℕ), rise g f j y ∈ U →
        -altitude g f d y (j+1) ≤ r^2 * (-altitude g f d y j) ∧
        altitude g f d y j ≤ r^2 * altitude g f d y (j+1) := by
  let D := sample g f d
  obtain ⟨B,_,hb⟩ := rise_increment g f
  let R := fun n : ℕ => {x : M | |D.height x| ≤ ((n:ℝ)+1) * (D.level 1 x - D.height x)}
  have hm : Monotone (fun n => interior (R n)) := by
    intro i j hij
    apply interior_mono
    intro x hx
    exact le_trans hx (mul_le_mul_of_nonneg_right
      (add_le_add_left (Nat.cast_le.mpr hij) _) (sub_nonneg.mpr (D.ge x 1)))
  have he : S ⊆ ⋃ n, interior (R n) := by
    intro x hx
    obtain ⟨A,hA,ha⟩ := hc.control x (h.stationary x hx)
    obtain ⟨n,hn⟩ := exists_nat_gt (A*B)
    refine mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [ha] with y hy
    rw [h.value x hx] at hy
    have hd : gradSq g f y ≤ B * (D.level 1 y - D.height y) := by
      unfold D
      rw [sample_step]
      exact hb y
    refine hy.trans ((mul_le_mul_of_nonneg_left hd hA.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hn]) (sub_nonneg.mpr (D.ge y 1))
  obtain ⟨n,hn⟩ := h.compact.elim_directed_cover _ (fun _ => isOpen_interior) he hm.directed_le
  obtain ⟨r,hr,hr',hd⟩ := Band.decay_rate (A := (n:ℝ)+1) (by positivity)
  refine ⟨r,hr,hr',fun δ hδ => ⟨interior (R n) ∩ {x | |f x - d| < δ^2},
    isOpen_interior.inter (isOpen_lt (f.contMDiff.continuous.sub continuous_const).abs
      continuous_const),fun x hx => ⟨hn hx,?_⟩,fun _ hy => le_of_lt hy.2,?_⟩⟩
  · simp only [mem_ofPred,h.value x hx,sub_self,abs_zero]
    positivity
  intro y j hy
  have hu := hd _ _ (D.ge _ 1) (interior_subset hy.1)
  simp only [altitude,rise_succ]
  simpa only [D,sample,Band.Orbit.level,Nat.cast_one] using hu


end AncientKRF.Soliton.Hamiltonian
end

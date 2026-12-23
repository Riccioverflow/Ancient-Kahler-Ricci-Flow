import KRFRank.BuildWindow
import KRFRank.RiseIncrement
import KRFRank.SignedHamiltonian

/-! # Closed trapping regions inside any prescribed critical neighborhood -/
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

theorem CriticalSubset.window (h : CriticalSubset g f S d k) (hc : Controlled g f)
    {U : Set M} (ho : IsOpen U) (hs : S ⊆ U) :
    ∃ W : Band.Window (sample g f d), W.region ⊆ U ∧
      ∀ x ∈ W.safe, (sample g f d).height x = 0 → x ∈ S := by
  let D := sample g f d
  obtain ⟨B,_,hb⟩ := rise_increment g f
  let R := fun n : ℕ => {x : M | x ∈ U ∧ (gradFun g f x = 0 → x ∈ S) ∧
    |D.height x| ≤ ((n:ℝ)+1) * (D.level 1 x - D.height x)}
  have hm : Monotone (fun n => interior (R n)) := by
    intro i j hij
    apply interior_mono
    intro x hx
    have hg := sub_nonneg.mpr (D.ge x 1)
    exact ⟨hx.1,hx.2.1,hx.2.2.trans (mul_le_mul_of_nonneg_right
      (add_le_add_left (Nat.cast_le.mpr hij) _) hg)⟩
  have he : S ⊆ ⋃ n, interior (R n) := by
    intro x hx
    obtain ⟨A,hA,ha⟩ := hc.control x (h.stationary x hx)
    obtain ⟨n,hn⟩ := exists_nat_gt (A*B)
    refine mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [ho.mem_nhds (hs hx),h.isolated x hx,ha] with y hy hy' hy''
    rw [h.value x hx] at hy''
    refine ⟨hy,hy',?_⟩
    have hd : gradSq g f y ≤ B * (D.level 1 y - D.height y) := by
      unfold D
      rw [sample_step]
      exact hb y
    refine hy''.trans ((mul_le_mul_of_nonneg_left hd hA.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hn]) (sub_nonneg.mpr (D.ge y 1))
  obtain ⟨n,hn⟩ := h.compact.elim_directed_cover _ (fun _ => isOpen_interior) he hm.directed_le
  obtain ⟨Y,hY,hSY,hYU,_⟩ := exists_open_between_and_isCompact_closure
    h.compact isOpen_interior hn
  have hr : closure Y ⊆ R n := hYU.trans interior_subset
  obtain ⟨p,hp⟩ := h.nonempty
  have hz : D.height p = 0 := sub_eq_zero.mpr (h.value p hp)
  obtain ⟨W,hw,hw'⟩ := Band.build (D := D) isClosed_closure
    (hSY.trans (interior_maximal subset_closure hY)) (fun _ => step_separates g f d)
    (fun _ hy he => (hr hy).2.1 (fixed_of_equal he))
    ⟨p,hp,hz,sample_fixed (h.stationary p hp)⟩ (A := (n:ℝ)+1) (by simp)
    (fun _ hy => (hr hy).2.2)
  exact ⟨W,by rw [hw]; exact fun _ hx => (hr hx).1,hw'⟩


end AncientKRF.Soliton.Hamiltonian
end

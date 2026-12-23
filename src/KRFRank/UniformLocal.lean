import KRFRank.SlowNear

/-! # A common radius and bound for short orbits close to the critical set -/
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

variable {S : Set M} {k : ℕ}

def LocallySlow (g : SmoothRiemannianMetric I₁ M) (f : SF) (k : ℕ) (p : M) :=
  ∃ W ∈ 𝓝 p, ∃ C : ℝ, 0 < C ∧ ∀ (y : M) (n : ℕ),
    (∀ j : ℕ, j ≤ n → rise g f j y ∈ W) → SlowSpace g f k C n y

theorem uniform_local (hs : IsCompact S) (h : ∀ p ∈ S, LocallySlow g f k p) :
    ∃ U : Set M, IsOpen U ∧ S ⊆ U ∧ ∃ C : ℝ, 0 < C ∧ ∃ b : ℝ, 0 < b ∧
      ∀ y ∈ U, ∀ n : ℕ, (∀ j : ℕ, j ≤ n → dist y (rise g f j y) ≤ b) →
        SlowSpace g f k C n y := by
  let c (i : ℕ) : ℝ := i + 1
  have hp (i : ℕ) : 0 < c i := by unfold c; positivity
  let G (i : ℕ) := {y : M | ∀ n : ℕ, (∀ j : ℕ, j ≤ n → dist y (rise g f j y) ≤ (c i)⁻¹) →
    SlowSpace g f k (c i) n y}
  have hm : Monotone (fun i => interior (G i)) := by
    intro i j hij
    have hl : c i ≤ c j := add_le_add_left (Nat.cast_le.mpr hij) _
    apply interior_mono
    intro y hy n ht
    exact (hy n (fun l hle => (ht l hle).trans (inv_anti₀ (hp i) hl))).mono hl
  have he : S ⊆ ⋃ i, interior (G i) := by
    intro p hps
    obtain ⟨W,hW,C,_,hb⟩ := h p hps
    obtain ⟨a,ha,hw⟩ := Metric.mem_nhds_iff.mp hW
    obtain ⟨i,hi⟩ := exists_nat_gt (max C (a/2)⁻¹)
    have hl : max C (a/2)⁻¹ ≤ c i := hi.le.trans (le_add_of_nonneg_right zero_le_one)
    have hv : (c i)⁻¹ ≤ a/2 := (inv_le_comm₀ (hp i) (by positivity)).mpr ((le_max_right _ _).trans hl)
    refine mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [Metric.ball_mem_nhds p (show 0 < a/2 by positivity)] with y hy
    intro n ht
    refine (hb y n (fun j hj => hw (Metric.mem_ball.mpr ?_))).mono ((le_max_left _ _).trans hl)
    have h₁ := (ht j hj).trans hv
    rw [dist_comm] at h₁
    linarith only [h₁,Metric.mem_ball.mp hy,dist_triangle (rise g f j y) y p]
  obtain ⟨i,hi⟩ := hs.elim_directed_cover _ (fun _ => isOpen_interior) he hm.directed_le
  exact ⟨_,isOpen_interior,hi,c i,hp i,(c i)⁻¹,inv_pos.mpr (hp i),fun _ hy => interior_subset hy⟩


end AncientKRF.Soliton.Hamiltonian
end

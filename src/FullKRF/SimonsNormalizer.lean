import FullKRF.SimonsSystem
import FullKRF.TraceProjection

/-! # A skew normalizer orthogonal to the skew centralizer belongs to the algebra -/
noncomputable section
namespace AncientKRF.Paper.Simons
open Rigidity CurvatureTrace
open scoped RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "EndV" => Module.End ℝ V
local notation "𝓡" => Rigidity.Operator V
variable {H : Submodule ℝ (Module.End ℝ V)}
    {R T : Rigidity.Operator V} {A B : Module.End ℝ V} {x y z w : V}
    {U : Submodule ℝ (Rigidity.Operator V)} {E : Submodule ℝ V}

open LinearMap
variable [FiniteDimensional ℝ V]

theorem skew_zero_of_trace (ha : Skew (innerₗ V) A)
    (ht : trace ℝ V (A * A) = 0) : A = 0 := by
  classical
  let e := stdOrthonormalBasis ℝ V
  have h := trace_sq (innerₗ V) e.toBasis (orthonormal_iff_ite.mp e.orthonormal) ha
  rw [ht,neg_zero] at h
  apply e.toBasis.ext
  intro i
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => real_inner_self_nonneg)).mp
      h.symm i (Finset.mem_univ i))

theorem System.normalizer (hs : System H) (ha : Skew (innerₗ V) A)
    (hn : ∀ X ∈ H, A * X - X * A ∈ H)
    (ht : ∀ Z : EndV, Skew (innerₗ V) Z → (∀ X ∈ H, X * Z = Z * X) →
      trace ℝ V (Z * A) = 0) : A ∈ H := by
  classical
  let e := stdOrthonormalBasis ℝ V
  have hp : ∀ v : V, v ≠ 0 → 0 < innerₗ V v v := fun _ hv => real_inner_self_pos.mpr hv
  obtain ⟨C,hC,ho⟩ := trace_projection H e.toBasis
    (orthonormal_iff_ite.mp e.orthonormal) hp (fun Z => hs.skew Z.property) A
  let Z := A - C
  have hZ : Skew (innerₗ V) Z := by
    intro u v
    change ⟪A u - C u,v⟫ = -⟪u,A v - C v⟫
    rw [inner_sub_left,inner_sub_right,hs.skew hC]
    have hu : ⟪A u,v⟫ = -⟪u,A v⟫ := ha u v
    rw [hu]; ring
  have hc (X) (hx : X ∈ H) : X * Z = Z * X := by
    let W := Z * X - X * Z
    have hw : W ∈ H := by
      have h := H.sub_mem (hn _ hx) (hs.closed hC hx)
      convert h using 1
      unfold W Z
      noncomm_ring
    have h₀ := ho _ (hs.closed hw hx)
    change trace ℝ V (Z * (W * X - X * W)) = 0 at h₀
    rw [mul_sub,map_sub,← mul_assoc,← mul_assoc,trace_mul_comm ℝ (Z * W) X,
      ← mul_assoc] at h₀
    have hh : trace ℝ V (W * W) = 0 := by
      change trace ℝ V ((Z * X - X * Z) * W) = 0
      rw [sub_mul,map_sub]
      exact sub_eq_zero.mpr (sub_eq_zero.mp h₀).symm
    exact (sub_eq_zero.mp (skew_zero_of_trace (hs.skew hw) hh)).symm
  have h₀ : trace ℝ V (Z * Z) = 0 := by
    change trace ℝ V (Z * (A - C)) = 0
    rw [mul_sub,map_sub,ht Z hZ hc,show trace ℝ V (Z * C) = 0 from ho _ hC,sub_zero]
  rwa [sub_eq_zero.mp (skew_zero_of_trace hZ h₀)]

end AncientKRF.Paper.Simons
end

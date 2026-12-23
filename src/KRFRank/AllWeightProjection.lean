import KRFRank.FullWeightBasis
import KRFRank.ProjectedMinimum

/-! # Projection onto the zero weights in arbitrary dimension -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Soliton
open Symmetry TwoPlanes DifferentialGeometry.Geometry.Operator
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Rk" => Module.finrank ℝ E
open DifferentialGeometry.Analysis.ODE
variable {σ a : ℝ}


def WeightSign (g : SmoothRiemannianMetric I₁ M) (p : M) (σ : ℝ) : Prop :=
  ∀ (v : TangentSpace I₁ p) (a : ℝ), v ≠ 0 → Weight g p v a → 0 ≤ σ * a

theorem WeightSign.projector (hw : WeightSign g p σ) (hk : IsKahler g J)
    (hb : StrictBK g J) (hs : gradientRicciSoliton g f 1) (hn : σ ≠ 0) :
    ∃ P : E →L[ℝ] E, (∀ u, P (P u) = P u) ∧ (∀ u, Weight g p (P u) 0) ∧
      ∀ v : E, P v = 0 → v ≠ 0 → 0 < hessFun g (signed σ f) p v v := by
  let W : Submodule ℝ (TangentSpace I₁ p) :=
    { carrier := {v | Weight g p v 0}
      zero_mem' := by
        change Weight g p 0 0
        rw [Weight,map_zero,smul_zero]
      add_mem' := fun {u v} hu hv => by
        change Weight g p u 0 at hu
        change Weight g p v 0 at hv
        change Weight g p (u+v) 0
        rw [Weight,map_add,hu,hv,smul_add]
      smul_mem' := fun r v hv => by
        change Weight g p v 0 at hv
        change Weight g p (r • v) 0
        rw [Weight,map_smul,hv,smul_comm] }
  obtain ⟨P,hP⟩ := exists_projector g W
  let L : E →ₗ[ℝ] E := P
  refine ⟨L.toContinuousLinearMap,fun u => ?_,fun u => (hP u).1,fun v hv hv' => ?_⟩
  · change P (P u) = P u
    by_contra he
    have ha := g.pos p _ (sub_ne_zero.mpr he)
    rw [map_sub (g.inner p),sub_apply,(hP (P u)).2 _ (W.sub_mem (hP _).1 (hP _).1),sub_self] at ha
    exact lt_irrefl _ ha
  obtain ⟨e,r,he,hr⟩ := weight_basis hk hb p
  have hpos (i : Fin Rk) := hw _ _ (e.ne_zero i) (hr i)
  rw [signed_hess,hess_weight_sum hs he hr,Finset.mul_sum]
  apply Finset.sum_pos'
  · intro i _
    rw [← mul_assoc]
    exact mul_nonneg (hpos i) (sq_nonneg _)
  have hex : ∃ i, g.inner p (e i) v ≠ 0 := by
    by_contra! hz
    exact hv' ((orth_coordinates e he v).symm.trans (by simp [hz]))
  obtain ⟨i,hi⟩ := hex
  have hh : r i ≠ 0 := by
    intro hz
    have hem : Weight g p (e i) 0 := by rw [← hz]; exact hr i
    have hc := (hP v).2 _ hem
    change P v = 0 at hv
    rw [hv,map_zero,zero_apply,g.symm] at hc
    exact hi hc.symm
  refine ⟨i,Finset.mem_univ i,?_⟩
  rw [← mul_assoc]
  exact mul_pos (lt_of_le_of_ne' (hpos i) (mul_ne_zero hn hh)) (sq_pos_of_ne_zero hi)

end AncientKRF.Soliton
end

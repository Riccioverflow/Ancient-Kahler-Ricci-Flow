import KRFRank.NewtonTop
import KRFRank.NewtonChange
import KRFRank.RegularTest

/-! # The Hessian of a shrinking Kähler soliton has paired spectrum -/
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

variable [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M]

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Operator

variable {hk : IsKahler g J} {t : ℝ} {x : M} {r : ℝ}


omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [CompactSpace M] in
theorem paired_spectrum (hk : IsKahler g J)
    {e : Module.Basis (Fin Rk) ℝ (TangentSpace I₁ p)} {d : Fin Rk → ℝ}
    (he : ∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0)
    (hd : ∀ i, Weight g p (e i) (d i)) : Newton.Paired d Finset.univ := by
  classical
  intro a
  let S := Finset.univ.filter fun i => d i = a
  let B : S → TangentSpace I₁ p := fun i => e i.val
  have hi : LinearIndependent ℝ B := e.linearIndependent.comp _ Subtype.val_injective
  have hs : Submodule.span ℝ (Set.range B) = weightSpace g p a := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change Weight g p (e i.val) a
      rw [← (Finset.mem_filter.mp i.property).2]
      exact hd i.val
    intro v hv
    have hw := weight_mem.mp hv
    rw [← orth_coordinates e he v]
    apply Submodule.sum_mem
    intro i _
    by_cases hia : d i = a
    · have him : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hia⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,him⟩,rfl⟩)
    have hR := ricciTensor_symm g p (e i) v
    rw [← inner_ricciSharp,← inner_ricciSharp,hd i,hw,map_smul,map_smul,smul_apply,smul_apply,
      smul_eq_mul,smul_eq_mul,g.symm p v] at hR
    have hz : g.inner p (e i) v = 0 := by
      apply (mul_eq_zero.mp (show (d i-a) * g.inner p (e i) v = 0 by
        linarith only [hR])).resolve_left (sub_ne_zero.mpr hia)
    rw [hz,zero_smul]
    exact Submodule.zero_mem _
  have hdim := finrank_span_eq_card hi
  rw [hs,Fintype.card_coe] at hdim
  change Even S.card
  rw [← hdim]
  exact even_weightSpace hk p a

end AncientKRF.Soliton
end

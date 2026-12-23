import KRFRank.UnitFrame
import Mathlib.LinearAlgebra.Determinant

/-! # A nonvanishing matching between two bases by the determinant expansion -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry

namespace AncientKRF.Soliton

theorem match_coordinates {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] (u v : Module.Basis ι ℝ V) :
    ∃ σ : Equiv.Perm ι, ∀ i, v.repr (u i) (σ i) ≠ 0 := by
  by_contra! h
  apply (v.isUnit_det u).ne_zero
  rw [Module.Basis.det_apply,Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  obtain ⟨i,hi⟩ := h σ
  have he : ∏ j, v.toMatrix u (σ j) j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hi
  rw [he,smul_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem match_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {x : M}
    (u v : Module.Basis ι ℝ (TangentSpace 𝓘(ℝ,E) x))
    (hv : ∀ i j, g.inner x (v i) (v j) = if i = j then 1 else 0) :
    ∃ σ : Equiv.Perm ι, ∀ i, g.inner x (u i) (v (σ i)) ≠ 0 := by
  obtain ⟨σ,hσ⟩ := match_coordinates u v
  refine ⟨σ,fun i => ?_⟩
  rw [g.symm,← v.sum_repr (u i)]
  simp only [map_sum,map_smul,smul_eq_mul,hv]
  simpa using hσ i

end AncientKRF.Soliton
end

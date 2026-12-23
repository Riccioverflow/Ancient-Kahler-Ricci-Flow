import KRFRank.FixedVector

/-! # The two weights detect the kernel of the Hessian -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.ODE

namespace AncientKRF.Soliton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M} {f : C^∞⟮I,M;ℝ⟯}

set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open TwoPlanes
variable {p : M} {e : Module.Basis (Fin 4) ℝ (TangentSpace I p)} {a b : ℝ}

omit [I.Boundaryless] [CompleteSpace E] in
theorem Weight.orthogonal {u v : TangentSpace I p} (hu : Weight g p u a)
    (hv : Weight g p v b) (h : a ≠ b) : g.inner p u v = 0 := by
  have he : g.inner p (ricciSharp g p u) v = g.inner p (ricciSharp g p v) u := by
    rw [inner_ricciSharp,inner_ricciSharp,ricciTensor_symm g p u v]
  rw [hu,hv,map_smul,smul_apply,smul_eq_mul,map_smul,smul_apply,smul_eq_mul,g.symm p v u] at he
  exact (mul_eq_zero.mp (show (a-b)*g.inner p u v = 0 by linarith only [he])).resolve_left
    (sub_ne_zero.mpr h)

omit [I.Boundaryless] in
theorem WeightFrame.zero_iff (hw : WeightFrame g p e a b) :
    (∀ v : TangentSpace I p, Weight g p v 0 → v = 0) ↔ a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · intro h
    constructor
    · intro ha
      exact e.ne_zero 0 (h (e 0) (by simpa [ha] using hw.eigen 0))
    · intro hb
      exact e.ne_zero 2 (h (e 2) (by simpa [hb] using hw.eigen 2))
  rintro ⟨ha,hb⟩ v hv
  have hh (i : Fin 4) : g.inner p v (e i) = 0 :=
    hv.orthogonal (hw.eigen i) (by split <;> exact Ne.symm (by assumption))
  apply inner_ext_at g p
  intro w
  rw [map_zero]
  conv_lhs => arg 2; rw [← e.sum_repr w]
  simp only [map_sum,map_smul,smul_eq_mul,hh,mul_zero,Finset.sum_const_zero]
  rfl

end AncientKRF.Soliton
end

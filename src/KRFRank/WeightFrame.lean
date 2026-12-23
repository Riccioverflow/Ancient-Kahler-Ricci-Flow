import KRFRank.SolitonWeights
import KRFRank.RicciSpectrum

/-! # The two weights of a Kähler surface at a critical point -/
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

structure WeightFrame (g : SmoothRiemannianMetric I M) (p : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I p)) (a b : ℝ) : Prop where
  orth : ∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0
  eigen : ∀ i, Weight g p (e i) (if i.val < 2 then a else b)
  ordered : a ≤ b
  trace : metricScalarAt g p = 2 - 2*(a + b)

variable {p : M} {e : Module.Basis (Fin 4) ℝ (TangentSpace I p)} {a b : ℝ}

omit [I.Boundaryless] [CompleteSpace E] in
theorem weight_from_diagonal {r : Fin 4 → ℝ}
    (ho : ∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0)
    (hr : ∀ i j, ricciTensor g p (e i) (e j) = if i = j then r i else 0) (i : Fin 4) :
    Weight g p (e i) (1/2 - r i) := by
  apply inner_ext_at g p
  intro w
  rw [inner_ricciSharp,map_smul,smul_apply,smul_eq_mul,sub_sub_cancel]
  conv_lhs => arg 2; rw [← e.sum_repr w]
  conv_rhs => arg 2; arg 2; rw [← e.sum_repr w]
  simp only [map_sum,map_smul,smul_eq_mul,hr,ho,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split <;> ring

theorem weight_frame (hk : IsKahler g J) (hb : BKAt g J p) (hd : Module.finrank ℝ E = 4) :
    ∃ (e : Module.Basis (Fin 4) ℝ (TangentSpace I p)) (a b : ℝ), WeightFrame g p e a b := by
  obtain ⟨e,r,s,ho,hr,ht,hl⟩ := ricci_paired hk hb hd
  refine ⟨e,1/2-r,1/2-s,ho,?_,by linarith,by linarith⟩
  intro i
  have h := weight_from_diagonal (r := fun j => if j.val < 2 then r else s) ho hr i
  split <;> rename_i hi <;> simpa only [hi,ite_true,ite_false] using h

omit [I.Boundaryless] in
theorem WeightFrame.ricci (h : WeightFrame g p e a b) (i : Fin 4) :
    ricciTensor g p (e i) (e i) = 1/2 - (if i.val < 2 then a else b) := by
  rw [← inner_ricciSharp,h.eigen i,map_smul,smul_apply,smul_eq_mul,h.orth,ite_eq_left rfl,mul_one]

omit [I.Boundaryless] in
theorem WeightFrame.value (h : WeightFrame g p e a b)
    (hn : hamiltonNormalized g f 1) (hp : gradFun g f p = 0) :
    f p - 2 = -2*(a+b) := by
  have he := hn p
  rw [hp,map_zero,add_zero,one_mul] at he
  linarith only [h.trace,he]

end AncientKRF.Soliton
end

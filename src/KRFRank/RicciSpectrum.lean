import KRFRank.RicciComponents
import KRFRank.RicciDiagonal

/-! # Paired Ricci eigenvalues at every point of a Kähler surface -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1000000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open Set Filter
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f : Module.Basis ι ℝ (TangentSpace I x)} {r : ι → ℝ}


theorem ricci_max_line (hk : IsKahler g J) (hb : BKAt g J x)
    (hd : Module.finrank ℝ E = 4) :
    ∃ a, g.inner x a a = 1 ∧ ∀ z, g.inner x z z = 1 →
      ricciTensor g x z z ≤ ricciTensor g x a a := by
  obtain ⟨b,d,hb',hr,_⟩ := hk.ricci_eigenframe x hb
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0,by omega⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ d ⟨i₀,Finset.mem_univ _⟩
  have he (j) (z) : ricciTensor g x (b j) z = d j * g.inner x (b j) z := by
    rw [← inner_ricEndoRaisedFib,hr,map_smul,smul_apply,smul_eq_mul]
  refine ⟨b i,by simp [hb'],?_⟩
  intro z hz
  rw [he, hb',ite_eq_left rfl,← hz]
  conv_lhs => arg 1; rw [← orth_coordinates b hb' z]
  conv_rhs => arg 2; arg 1; rw [← orth_coordinates b hb' z]
  simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,he,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right (hi j hj) (mul_self_nonneg _)

theorem ricci_paired (hk : IsKahler g J) (hb : BKAt g J x)
    (hd : Module.finrank ℝ E = 4) :
    ∃ (b : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (a c : ℝ),
      (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) ∧
      (∀ i j, ricciTensor g x (b i) (b j) = if i = j then
        (if i.val < 2 then a else c) else 0) ∧
      metricScalarAt g x = 2 * (a+c) ∧ c ≤ a := by
  obtain ⟨u,hu,hm⟩ := ricci_max_line hk hb hd
  obtain ⟨v,he⟩ := extend_unit hk hd hu
  generalize hq : (![u,J x u,v,J x v] : Fin 4 → TangentSpace I x) = e at he
  have hu' : e 0 = u := by rw [← hq]; rfl
  obtain ⟨b,rfl⟩ := he.basis hd
  refine ⟨b,ricciTensor g x u u,ricciTensor g x (b 2) (b 2),he.orth,
    he.max_diagonal hk (by rw [hu']) hm,?_,hm _ (by simp [he.orth])⟩
  rw [he.scalar_lines hk hd,hu']

end AncientKRF.TwoPlanes
end

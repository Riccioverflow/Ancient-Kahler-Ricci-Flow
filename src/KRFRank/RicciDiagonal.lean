import KRFRank.RicciTraceFrame
import KRFRank.HolFrame

/-! # Diagonalizing Ricci at a maximizing complex line -/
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
variable {e : Fin 4 → TangentSpace I x}

variable {c : ℝ}

omit [I.Boundaryless] [CompleteSpace E] in
theorem ric_upper (hb : ∀ z, g.inner x z z = 1 → ricciTensor g x z z ≤ c)
    (w : TangentSpace I x) : ricciTensor g x w w ≤ c * g.inner x w w := by
  by_cases hw : w = 0
  · simp [hw]
  obtain ⟨r,hr,h⟩ := unit_scale hw g
  have h₁ := hb _ h
  simp only [map_smul,smul_apply,smul_eq_mul] at h h₁
  apply le_of_mul_le_mul_left _ hr
  apply le_of_mul_le_mul_left _ hr
  rw [mul_left_comm r c,mul_left_comm r c,h,mul_one]
  exact h₁

omit [I.Boundaryless] [CompleteSpace E] in
theorem ric_eigen (hu : g.inner x u u = 1) (hm : ricciTensor g x u u = c)
    (hb : ∀ z, g.inner x z z = 1 → ricciTensor g x z z ≤ c)
    (w : TangentSpace I x) : ricciTensor g x u w = c * g.inner x u w := by
  have h (r : ℝ) : 0 ≤ (0:ℝ) * (r*r) +
      2 * (c * g.inner x u w - ricciTensor g x u w) * r +
      (c * g.inner x w w - ricciTensor g x w w) := by
    have hi := ric_upper hb (r • u + w)
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hu,hm,g.symm x w u,
      ricciTensor_symm g x w u] at hi
    linarith only [hi]
  have hh := discrim_le_zero h
  unfold discrim at hh
  have hh' : (2 * (c * g.inner x u w - ricciTensor g x u w))^2 = 0 := by
    exact le_antisymm (by linarith only [hh]) (sq_nonneg _)
  linarith only [sq_eq_zero_iff.mp hh']

theorem Adapted.scalar_lines (he : Adapted g J x e) (hk : IsKahler g J)
    (hd : Module.finrank ℝ E = 4) :
    metricScalarAt g x = 2 * (ricciTensor g x (e 0) (e 0) + ricciTensor g x (e 2) (e 2)) := by
  let a := finCongr hd
  have orth (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (e (a i)) (e (a j)) = if i = j then 1 else 0 := by
    simp only [he.orth,a.injective.eq_iff]
  have move (z : TangentSpace I x) : (∑ j, paperRm g x z (e (a j)) z (e (a j))) =
      ricciTensor g x z z := by
    simpa only [Function.comp_apply,metricRicciAt_apply_eq_ricciTensor] using
      sectional_trace g x z (e ∘ a) orth
  rw [← mixedTrace_metric g x (e ∘ a) (e ∘ a) orth orth]
  unfold mixedTrace
  simp only [Function.comp_apply,move]
  rw [a.sum_comp (fun i => ricciTensor g x (e i) (e i)),Fin.sum_univ_four,
    he.first,he.second,hk.ricci_J_diag,hk.ricci_J_diag]
  ring

theorem Adapted.max_diagonal (he : Adapted g J x e) (hk : IsKahler g J)
    (hm : ricciTensor g x (e 0) (e 0) = c)
    (hb : ∀ z, g.inner x z z = 1 → ricciTensor g x z z ≤ c) (i j : Fin 4) :
    ricciTensor g x (e i) (e j) =
      if i = j then (if i.val < 2 then c else ricciTensor g x (e 2) (e 2)) else 0 := by
  have hu (k : Fin 4) : g.inner x (e k) (e k) = 1 := by simp [he.orth]
  have h₀ := ric_eigen (hu 0) hm hb
  have h₁ := ric_eigen (hu 1) (show ricciTensor g x (e 1) (e 1) = c by
    rw [he.first,hk.ricci_J_diag,hm]) hb
  have h₂ : ricciTensor g x (e 2) (e 3) = 0 := by
    rw [he.second]
    have h := hk.ricci_J x (e 2) (J x (e 2))
    rw [hk.square,map_neg,ricciTensor_symm] at h
    linarith only [h]
  have h₃ : ricciTensor g x (e 3) (e 3) = ricciTensor g x (e 2) (e 2) := by
    rw [he.second,hk.ricci_J_diag]
  fin_cases i <;> fin_cases j <;>
    norm_num [ricciTensor_symm g x (e 2) (e 0),ricciTensor_symm g x (e 2) (e 1),
      ricciTensor_symm g x (e 3) (e 0),ricciTensor_symm g x (e 3) (e 1),
      ricciTensor_symm g x (e 3) (e 2),h₀,h₁,h₂,h₃,he.orth]

end AncientKRF.TwoPlanes
end

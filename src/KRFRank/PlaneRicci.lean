import KRFRank.PlaneProduct

/-! # Ricci and scalar curvature of a pointwise product of two complex lines -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

namespace AncientKRF.TwoPlanes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 900000

variable {x : M} {e : Fin 4 → TangentSpace I x}

def part (g : SmoothRiemannianMetric I M) (x : M)
    (a b z w : TangentSpace I x) : ℝ :=
  g.inner x a z * g.inner x a w + g.inner x b z * g.inner x b w

def hol (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (x : M)
    (a : TangentSpace I x) : ℝ :=
  bisec (paperRm g x) (J x) a a

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E]
    [FiniteDimensional ℝ E] in
theorem Adapted.inner (h : Adapted g J x e) (hd : Module.finrank ℝ E = 4)
    (z w : TangentSpace I x) :
    g.inner x z w = part g x (e 0) (e 1) z w + part g x (e 2) (e 3) z w := by
  conv_lhs => arg 1; rw [← h.coordinates hd z]
  simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,part]
  ring

theorem ProductAt.ricci_diag (h : ProductAt g J x e) (hd : Module.finrank ℝ E = 4)
    (z : TangentSpace I x) :
    ricciTensor g x z z =
      part g x (e 0) (e 1) z z * hol g J x (e 0) +
      part g x (e 2) (e 3) z z * hol g J x (e 2) := by
  let a := finCongr hd
  have orth (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (e (a i)) (e (a j)) = if i = j then 1 else 0 := by
    simp only [h.orth,a.injective.eq_iff]
  have hh := sectional_trace g x z (e ∘ a) orth
  rw [metricRicciAt_apply_eq_ricciTensor] at hh
  simp only [Function.comp_apply] at hh
  rw [← hh,a.sum_comp (fun i => paperRm g x z (e i) z (e i)),Fin.sum_univ_four]
  simp only [h.formula,area,part,hol,h.orth]
  norm_num
  ring

theorem ProductAt.ricci (h : ProductAt g J x e) (hd : Module.finrank ℝ E = 4)
    (z w : TangentSpace I x) :
    ricciTensor g x z w =
      part g x (e 0) (e 1) z w * hol g J x (e 0) +
      part g x (e 2) (e 3) z w * hol g J x (e 2) := by
  have eq := h.ricci_diag hd (z+w)
  simp only [map_add,add_apply,ricciTensor_symm g x w z,h.ricci_diag hd,part] at eq
  unfold part
  linarith only [eq]

theorem ProductAt.scalar (h : ProductAt g J x e) (hd : Module.finrank ℝ E = 4) :
    metricScalarAt g x = 2 * (hol g J x (e 0) + hol g J x (e 2)) := by
  let a := finCongr hd
  have orth (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (e (a i)) (e (a j)) = if i = j then 1 else 0 := by
    simp only [h.orth,a.injective.eq_iff]
  have move (u : TangentSpace I x) : (∑ j, paperRm g x u (e (a j)) u (e (a j))) =
      ricciTensor g x u u := by
    simpa only [Function.comp_apply,metricRicciAt_apply_eq_ricciTensor] using
      sectional_trace g x u (e ∘ a) orth
  rw [← mixedTrace_metric g x (e ∘ a) (e ∘ a) orth orth]
  unfold mixedTrace
  simp only [Function.comp_apply,move]
  rw [a.sum_comp (fun i => ricciTensor g x (e i) (e i)),Fin.sum_univ_four]
  norm_num [h.ricci_diag hd,part,h.orth]
  ring

end AncientKRF.TwoPlanes
end

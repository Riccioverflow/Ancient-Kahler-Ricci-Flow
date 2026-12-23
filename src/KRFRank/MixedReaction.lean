import KRFRank.Reaction
import KRFRank.PlaneRicci

/-! # The Ricci drift and the curvature reaction on every mixed plane -/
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
open Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1700000

variable {x : M} {e : Fin 4 → TangentSpace I x}

def Mixed (g : SmoothRiemannianMetric I M) (x : M) (e : Fin 4 → TangentSpace I x)
    (a b : TangentSpace I x) : Prop :=
  g.inner x (e 2) a = 0 ∧ g.inner x (e 3) a = 0 ∧
  g.inner x (e 0) b = 0 ∧ g.inner x (e 1) b = 0

variable {a b : TangentSpace I x}

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] in
theorem ProductAt.mixed (h : ProductAt g J x e) (hm : Mixed g x e a b)
    (z w : TangentSpace I x) : metricRm04At g x (vec4 a b z w) = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hm
  have hh : paperRm g x a b z w = 0 := by simp [h.formula,area,h₁,h₂,h₃,h₄]
  simpa only [paperRm,neg_eq_zero,metricRm04StandardAt_apply] using hh

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] in
theorem ProductAt.slots (h : ProductAt g J x e) (hm : Mixed g x e a b)
    (i : Fin 4) (z : TangentSpace I x) :
    metricRm04At g x (Function.update (vec4 a b a b) i z) = 0 := by
  have h' (u v : TangentSpace I x) : metricRm04At g x (vec4 u v a b) = 0 := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hm
    have hh : paperRm g x u v a b = 0 := by simp [h.formula,area,h₁,h₂,h₃,h₄]
    simpa only [paperRm,neg_eq_zero,metricRm04StandardAt_apply] using hh
  fin_cases i
  · convert h' z b using 2; funext j; fin_cases j <;> rfl
  · convert h' a z using 2; funext j; fin_cases j <;> rfl
  · convert h.mixed hm z b using 2; funext j; fin_cases j <;> rfl
  · convert h.mixed hm a z using 2; funext j; fin_cases j <;> rfl

theorem ProductAt.drift (h : ProductAt g J x e) (hm : Mixed g x e a b) :
    ricciDrift g x (vec4 a b a b) = 0 := by
  rw [ricciDrift_apply]
  have z1 := h.slots hm 0 (ricciSharp g x a)
  have z2 := h.slots hm 1 (ricciSharp g x b)
  have z3 := h.slots hm 2 (ricciSharp g x a)
  have z4 := h.slots hm 3 (ricciSharp g x b)
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_).trans
    (show (0:ℝ)+0+0+0 = 0 by norm_num)
  · convert z1 using 2; funext j; fin_cases j <;> rfl
  · convert z2 using 2; funext j; fin_cases j <;> rfl
  · convert z3 using 2; funext j; fin_cases j <;> rfl
  · convert z4 using 2; funext j; fin_cases j <;> rfl

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E]
    [FiniteDimensional ℝ E] in
theorem Adapted.basis (h : Adapted g J x e) (hd : Module.finrank ℝ E = 4) :
    ∃ f : Module.Basis (Fin 4) ℝ (TangentSpace I x), ⇑f = e := by
  have hi : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have he := congrArg (g.inner x (e i)) ha
    simpa [map_sum,map_smul,smul_eq_mul,h.orth] using he
  have hdim : Fintype.card (Fin 4) = Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin]
    exact hd.symm
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hi hdim,
    coe_basisOfLinearIndependentOfCardEqFinrank hi hdim⟩

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem ProductAt.reaction (h : ProductAt g J x e) (hm : Mixed g x e a b)
    (hd : Module.finrank ℝ E = 4) :
    curvatureQuadraticCombination g (metricRm04 g) x (vec4 a b a b) = 0 := by
  obtain ⟨f,rfl⟩ := h.toAdapted.basis hd
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hm
  rw [combination g x f h.orth]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
  fin_cases i <;> norm_num [h.formula,area,h₁,h₂,h₃,h₄,h.orth]

end AncientKRF.TwoPlanes
end

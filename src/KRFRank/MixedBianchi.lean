import KRFRank.MixedDerivative

/-! # The differential Bianchi identity in the two complex planes -/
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

set_option backward.isDefEq.respectTransparency false

def VanishingMixed (g : SmoothRiemannianMetric I M) (x : M)
    (e : Fin 4 → TangentSpace I x) : Prop :=
  ∀ a b, Mixed g x e a b → ∀ u z w, dRm g x u a b z w = 0

def firstPlane (i : Fin 4) : Bool := decide (i.val < 2)

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M]
    [FiniteDimensional ℝ E] in
theorem Adapted.mixed_of_indices (h : Adapted g J x e) {i j : Fin 4}
    (hi : firstPlane i = true) (hj : firstPlane j = false) : Mixed g x e (e i) (e j) := by
  fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [Mixed,h.orth]

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem dRm_eq_vec (g : SmoothRiemannianMetric I M) (x : M)
    (u a b z w : TangentSpace I x) :
    dRm g x u a b z w = metricNabla0S g (metricRm04 g) x (vec5 u a b z w) := by
  unfold dRm
  congr 1
  funext i
  fin_cases i <;> rfl

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem dRm_skew (g : SmoothRiemannianMetric I M) (x : M)
    (u a b z w : TangentSpace I x) :
    dRm g x u a b z w = -dRm g x u b a z w := by
  rw [dRm_eq_vec,dRm_eq_vec]
  exact (Curvature.Metric.levi_civita_covariant_riemann_symmetries g (x := x)).2.1 u b a z w

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem dRm_pair (g : SmoothRiemannianMetric I M) (x : M)
    (u a b z w : TangentSpace I x) :
    dRm g x u a b z w = dRm g x u z w a b := by
  rw [dRm_eq_vec,dRm_eq_vec]
  exact (Curvature.Metric.levi_civita_covariant_riemann_symmetries g (x := x)).2.2 u a b z w

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem dRm_bianchi (g : SmoothRiemannianMetric I M) (x : M)
    (u a b z w : TangentSpace I x) :
    dRm g x u a b z w + dRm g x a b u z w + dRm g x b u a z w = 0 := by
  rw [dRm_eq_vec,dRm_eq_vec,dRm_eq_vec]
  exact Curvature.Metric.levi_civita_second_bianchi g (x := x) u a b z w

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem VanishingMixed.separate (h : VanishingMixed g x e) (he : Adapted g J x e)
    {i j : Fin 4} (hij : firstPlane i ≠ firstPlane j)
    (u z w : TangentSpace I x) : dRm g x u (e i) (e j) z w = 0 := by
  cases hi : firstPlane i <;> cases hj : firstPlane j
  · exact (hij (hi.trans hj.symm)).elim
  · rw [dRm_skew,h _ _ (he.mixed_of_indices hj hi),neg_zero]
  · exact h _ _ (he.mixed_of_indices hi hj) _ _ _
  · exact (hij (hi.trans hj.symm)).elim

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem VanishingMixed.transverse (h : VanishingMixed g x e) (he : Adapted g J x e)
    {i j : Fin 4} (hij : firstPlane i ≠ firstPlane j)
    (k : Fin 4) (z w : TangentSpace I x) :
    dRm g x (e i) (e j) (e k) z w = 0 := by
  by_cases hjk : firstPlane j = firstPlane k
  · have hb := dRm_bianchi g x (e i) (e j) (e k) z w
    have hki : firstPlane k ≠ firstPlane i := by rw [← hjk]; exact Ne.symm hij
    rwa [h.separate he hki,h.separate he hij,add_zero,add_zero] at hb
  exact h.separate he hjk _ _ _

end AncientKRF.TwoPlanes
end

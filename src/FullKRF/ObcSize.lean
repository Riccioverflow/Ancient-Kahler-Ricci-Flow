import FullKRF.ObcShift
import KRFRank.PairDecay

/-! # Unit vector estimates for the space form perturbation -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Paper.Orthogonal
open TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "Vx" => TangentSpace I x
local notation "j" => J x
variable {T : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ} {α δ : ℝ}


open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField

variable {a b : TangentSpace I x}

omit [FiniteDimensional ℝ E] in
theorem unit_pair (hu : g.inner x u u = 1) (hv : g.inner x v v = 1) :
    |g.inner x u v| ≤ 1 := by
  have h₁ := metric_inner_self_nonneg g x (u+v)
  have h₂ := metric_inner_self_nonneg g x (u-v)
  simp only [map_add,add_apply,map_sub,sub_apply,hu,hv,g.symm x v u] at h₁ h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem space_bound (hk : IsKahler g J) (hδ : 0 ≤ δ)
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1)
    (ha : g.inner x a a = 1) (hb : g.inner x b b = 1) :
    |complexSpaceTensor g J (2*δ) x u v a b| ≤ 3*δ := by
  have hj (w : Vx) (hw : g.inner x w w = 1) :
      g.inner x (j w) (j w) = 1 := (hk.orthogonal x w w).trans hw
  have hm {A B : ℝ} (h₁ : |A| ≤ 1) (h₂ : |B| ≤ 1) : |A*B| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h₂).trans h₁
  have h₁ := abs_le.mp (hm (unit_pair hu ha) (unit_pair hv hb))
  have h₂ := abs_le.mp (hm (unit_pair hu hb) (unit_pair hv ha))
  have h₃ := abs_le.mp (hm (unit_pair hu (hj _ ha)) (unit_pair hv (hj _ hb)))
  have h₄ := abs_le.mp (hm (unit_pair hu (hj _ hb)) (unit_pair hv (hj _ ha)))
  have h₅ := abs_le.mp (hm (unit_pair hu (hj _ hv)) (unit_pair ha (hj _ hb)))
  unfold complexSpaceTensor
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*δ/4)]
  refine le_trans (b := 2*δ/4*6) (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · linarith

variable [CompleteSpace E]
theorem tensor_bound (hu : g.inner x u u = 1) (hv : g.inner x v v = 1)
    (ha : g.inner x a a = 1) (hb : g.inner x b b = 1) :
    |paperRm g x u v a b| ≤ rmNorm g x := by
  have he := abs_apply_le_sqrt_normSq_mul_prod g x 4 (metricRm04At g x)
    (vec4 u v a b)
  rw [Fin.prod_univ_four] at he
  change _ ≤ rmNorm g x * (Real.sqrt (g.inner x u u) * Real.sqrt (g.inner x v v) *
    Real.sqrt (g.inner x a a) * Real.sqrt (g.inner x b b)) at he
  rw [hu,hv,ha,hb,Real.sqrt_one,one_mul,one_mul,one_mul,mul_one] at he
  rw [paperRm,abs_neg]
  exact he

theorem part_bound (hk : IsKahler g J) (hδ : 0 ≤ δ)
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1)
    (ha : g.inner x a a = 1) (hb : g.inner x b b = 1) :
    |linePart (paperRm g x) (j) u v a b| ≤ 2 * rmNorm g x ∧
    |antiPart (paperRm g x) (j) u v a b| ≤ 2 * rmNorm g x ∧
    |linePart (shifted g J δ x) (j) u v a b - linePart (paperRm g x) (j) u v a b| ≤ 6*δ ∧
    |antiPart (shifted g J δ x) (j) u v a b - antiPart (paperRm g x) (j) u v a b| ≤ 6*δ := by
  have ha' := (hk.orthogonal x a a).trans ha
  have hb' := (hk.orthogonal x b b).trans hb
  have h₁ := abs_le.mp (tensor_bound hu ha hv hb)
  have h₂ := abs_le.mp (tensor_bound hu ha' hv hb')
  have h₃ := abs_le.mp (space_bound hk hδ hu ha hv hb)
  have h₄ := abs_le.mp (space_bound hk hδ hu ha' hv hb')
  simp only [linePart,antiPart,shifted,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

end AncientKRF.Paper.Orthogonal
end

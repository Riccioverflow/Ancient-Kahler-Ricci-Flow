import FullKRF.ObcShift

/-! # A continuous first-contact test that excludes orthogonal pairs on the boundary -/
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


def WeakOrth (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (x : M) : Prop :=
  ∀ u v : TangentSpace I x, g.inner x v u = 0 → g.inner x v (J x u) = 0 →
    0 ≤ bisec (paperRm g x) (J x) u v

/-- The first entry of the maximum excludes spurious zeros when W vanishes. -/
def gauge (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (W δ : ℝ)
    {x : M} (u v : TangentSpace I x) :=
  let B := bisec (paperRm g x) (J x) u v + δ * mass g J u v
  max B (W * B + 4 * overlap g J u v)

theorem gauge_boundary (h : WeakOrth g J x) (hδ : 0 < δ)
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1) :
    0 < gauge g J 0 δ u v := by
  have ho : 0 ≤ overlap g J u v := by unfold overlap; positivity
  apply lt_max_iff.mpr
  rcases ho.eq_or_lt with he|he
  · left
    have h₀ := h u v (by unfold overlap at he; nlinarith [sq_nonneg (g.inner x v (J x u))])
      (by unfold overlap at he; nlinarith [sq_nonneg (g.inner x v u)])
    rw [mass,hu,hv,← he]
    linarith
  · right
    rw [zero_mul,zero_add]
    positivity

variable {W : ℝ}

theorem gauge_le (hW : 0 < W) (h : gauge g J W δ u v ≤ 0) :
    test g J (4/W) δ u v ≤ 0 := by
  have he := (max_le_iff.mp h).2
  unfold test
  field_simp
  linarith only [he]

theorem gauge_lt (hW : 0 < W) (h : test g J (4/W) δ u v < 0) :
    gauge g J W δ u v < 0 := by
  have ho : 0 ≤ overlap g J u v := by unfold overlap; positivity
  apply max_lt_iff.mpr
  constructor
  · exact lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg
      (div_nonneg (by norm_num : (0:ℝ) ≤ 4) hW.le) ho)) h
  · unfold test at h
    field_simp at h
    linarith only [h]

theorem test_mono (g : SmoothRiemannianMetric I M) (J : TangentJ I M) {c d : ℝ}
    (h : c ≤ d) (δ : ℝ) (u v : Vx) : test g J c δ u v ≤ test g J d δ u v :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right h (by unfold overlap; positivity))

omit [FiniteDimensional ℝ E] in
theorem norm_scale (g : SmoothRiemannianMetric I M) (u : Vx) (r : ℝ) :
    g.inner x (r • u) (r • u) = r^2 * g.inner x u u := by
  simp only [map_smul,smul_apply,smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
theorem exists_unit_scale (g : SmoothRiemannianMetric I M) (hu : u ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ g.inner x (r • u) (r • u) = 1 := by
  have hp := g.pos x u hu
  refine ⟨(Real.sqrt (g.inner x u u))⁻¹,by positivity,?_⟩
  rw [norm_scale,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

variable [CompleteSpace E] [T2Space M] [I.Boundaryless] [BoundarylessManifold I M]

theorem test_scale (hk : IsKahler g J) (α δ : ℝ) (u v : Vx) (r s : ℝ) :
    test g J α δ (r • u) (s • v) = (r^2 * s^2) * test g J α δ u v := by
  have h := hk.identities x
  have hom := paperRm_smul g x
  unfold test
  rw [h.bisec_smul hom,h.b_symm u (s • v),h.bisec_smul hom,h.b_symm v u]
  simp only [mass,overlap,map_smul,smul_apply,smul_eq_mul]
  ring

theorem negative_unit (hk : IsKahler g J) (h : test g J α δ u v < 0) :
    ∃ z w : Vx, g.inner x z z = 1 ∧ g.inner x w w = 1 ∧ test g J α δ z w < 0 := by
  have hu : u ≠ 0 := by
    intro he
    have hh := test_scale hk α δ u v 0 1
    simp [he] at hh
    rw [he,hh] at h
    exact lt_irrefl _ h
  have hv : v ≠ 0 := by
    intro he
    have hh := test_scale hk α δ u v 1 0
    simp [he] at hh
    rw [he,hh] at h
    exact lt_irrefl _ h
  obtain ⟨r,hr,hr'⟩ := exists_unit_scale g hu
  obtain ⟨s,hs,hs'⟩ := exists_unit_scale g hv
  refine ⟨_,_,hr',hs',?_⟩
  rw [test_scale hk]
  exact mul_neg_of_pos_of_neg (by positivity) h

end AncientKRF.Paper.Orthogonal
end

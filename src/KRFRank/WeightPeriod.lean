import KRFRank.WeightAction

/-! # A global period gives a lower bound on every nonzero weight -/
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

open Rectangles
variable [CompactSpace M] [ConnectedSpace M] {p : M}
  {e : Module.Basis (Fin 4) ℝ (TangentSpace I p)} {a b : ℝ}

omit [ConnectedSpace M] in
theorem Weight.angle_of_identity {v : TangentSpace I p} (hw : Weight g p v a)
    (hv : g.inner p v v = 1) (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1)
    (hp : gradFun g f p = 0) {t : ℝ} (h : (action hk f t : M → M) = id) :
    Real.cos (a*t) = 1 := by
  have he := hw.linearization hk hs hp t
  rw [h,mfderiv_id] at he
  have ht : v = Real.cos (a*t) • v + Real.sin (a*t) • J p v := he
  have hz : g.inner p v (J p v) = 0 := by
    linarith only [Harnack.kahler_skew hk p v v,g.symm p v (J p v)]
  have h₁ := congrArg (g.inner p v) ht
  rw [map_add,map_smul,map_smul,hz,hv,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,mul_one] at h₁
  exact h₁.symm

theorem speed_bound {r c : ℝ} (hr : 0 < r) (hc : c ≠ 0)
    (h : Real.cos (c*(2*Real.pi/r)) = 1) : r ≤ |c| := by
  by_contra! hlt
  have hπ : 0 < 2*Real.pi := by positivity
  have hu : |c*(2*Real.pi/r)| < 2*Real.pi := by
    rw [abs_mul,abs_of_pos (div_pos hπ hr),← mul_div_assoc]
    exact (div_lt_iff₀ hr).mpr (by rw [mul_comm]; exact mul_lt_mul_of_pos_left hlt hπ)
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hu
  exact (mul_ne_zero hc (div_pos hπ hr).ne')
    ((Real.cos_eq_one_iff_of_lt_of_lt h₁ h₂).mp h)

theorem angle_at_period {r c : ℝ} (hr : 0 < r) (hc : c = 0 ∨ |c| = r) :
    Real.cos (c*(2*Real.pi/r)) = 1 ∧ Real.sin (c*(2*Real.pi/r)) = 0 := by
  rcases hc with h | h
  · simp [h]
  rcases (abs_eq hr.le).mp h with h | h
  · rw [h,mul_div_cancel₀ _ hr.ne',Real.cos_two_pi,Real.sin_two_pi]
    exact ⟨rfl,rfl⟩
  rw [h,neg_mul,mul_div_cancel₀ _ hr.ne',Real.cos_neg,Real.sin_neg,
    Real.cos_two_pi,Real.sin_two_pi,neg_zero]
  exact ⟨rfl,rfl⟩

theorem WeightFrame.period_of_speed (hw : WeightFrame g p e a b)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (hp : gradFun g f p = 0)
    {r : ℝ} (hr : 0 < r) (ha : a = 0 ∨ |a| = r) (hb : b = 0 ∨ |b| = r) :
    (action hk f (2*Real.pi/r) : M → M) = id :=
  hw.trivial_action hk hs hp _ (angle_at_period hr ha) (angle_at_period hr hb)

omit [ConnectedSpace M] in
theorem WeightFrame.speed_bound_left (hw : WeightFrame g p e a b)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (hp : gradFun g f p = 0)
    {r : ℝ} (hr : 0 < r) (ha : a ≠ 0) (h : (action hk f (2*Real.pi/r) : M → M) = id) :
    r ≤ |a| := by
  have h₁ : Weight g p (e 0) a := by simpa using hw.eigen 0
  exact speed_bound hr ha (h₁.angle_of_identity (by simp [hw.orth]) hk hs hp h)

end AncientKRF.Soliton
end

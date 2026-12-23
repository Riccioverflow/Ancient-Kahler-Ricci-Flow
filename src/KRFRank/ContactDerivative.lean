import KRFRank.ContactHessian

/-! # The horizontal derivative at contact decays with the exponential parameter -/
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

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {C b t r ε K : ℝ}

private theorem cancel_scale {q p d a L : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (ha : -C ≤ a) (hL : 0 ≤ L)
    (hh : d * (a + K*p^2) ≤ q)
    (hq : q ≤ 4*C*d*l + L*(4*C*d)^2) :
    K*p^2 ≤ C + 4*C*l + L*(4*C)^2 := by
  apply le_of_mul_le_mul_left _ hd
  have h₁ := mul_le_mul_of_nonneg_left hd' (show 0 ≤ d*L*(4*C)^2 by positivity)
  linarith only [h₁,hh,hq,mul_le_mul_of_nonneg_left ha hd.le]

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem TestContact.unit_derivative (h : TestContact g J B u ε K b)
    (hk : IsKahler g J) (hb : BKAt g J x) (hc : RiemannianMetricComplete g)
    (he : Einstein g l) (hl : 0 < l)
    (hK : 0 ≤ K) (hd : ε*slope K b (formAt B x u u) ≤ 1) (h₀ : 0 ≤ C)
    (hC : ∀ w, |formAt B x w w| ≤ C*g.inner x w w)
    (hC' : |roughLap0SField g B x (vec2 u u)| ≤ C) (hv : g.inner x v v = 1) :
    K * (metricNabla0S g B x (vec3 v u u))^2 ≤ C + 4*C*l + 2*(Rk:ℝ)*((Rk:ℝ)+2)*(4*C)^2 := by
  have hn := h.vertical hk ((complexBK_iff (hk.identities x)).mp hb) h₀ hC
  exact cancel_scale (mul_pos h.pos h.slope_pos) hd (abs_le.mp hC').1
    (by positivity) (h.trace hk hc hK hv) (hn.laplacian he hl)

theorem TestContact.derivative (h : TestContact g J B u ε K b)
    (hk : IsKahler g J) (hb : BKAt g J x) (hc : RiemannianMetricComplete g)
    (he : Einstein g l) (hl : 0 < l)
    (hK : 0 ≤ K) (hd : ε*slope K b (formAt B x u u) ≤ 1) (h₀ : 0 ≤ C)
    (hC : ∀ w, |formAt B x w w| ≤ C*g.inner x w w)
    (hC' : |roughLap0SField g B x (vec2 u u)| ≤ C) (v : TangentSpace I x) :
    K * (metricNabla0S g B x (vec3 v u u))^2 ≤
      (C + 4*C*l + 2*(Rk:ℝ)*((Rk:ℝ)+2)*(4*C)^2) * g.inner x v v := by
  have hs (s : ℝ) : metricNabla0S g B x (vec3 (s • v) u u) =
      s * metricNabla0S g B x (vec3 v u u) := by
    have h₁ : Function.update (vec3 (I := I) v u u) 0 (s • v) = vec3 (I := I) (s • v) u u := by
      funext j; fin_cases j <;> rfl
    have h₂ : Function.update (vec3 (I := I) v u u) 0 v = vec3 (I := I) v u u := by
      funext j; fin_cases j <;> rfl
    simpa only [h₁,h₂,smul_eq_mul] using (metricNabla0S g B x).map_update_smul (vec3 v u u) 0 s v
  by_cases hv : v = 0
  · have hz := hs 0
    rw [zero_smul,hv,zero_mul] at hz
    rw [hv,hz]; simp
  obtain ⟨a,ha,hv'⟩ := unit_scale hv g
  have h₁ := h.unit_derivative hk hb hc he hl hK hd h₀ hC hC' hv'
  rw [hs] at h₁
  apply le_of_mul_le_mul_left _ (pow_pos ha 2)
  rw [mul_left_comm (a^2) (C + 4*C*l + 2*(Rk:ℝ)*((Rk:ℝ)+2)*(4*C)^2),show a^2 * g.inner x v v = 1 by
    simpa [pow_two,mul_assoc] using hv',mul_one]
  linarith only [h₁]


end AncientKRF.TwoPlanes
end

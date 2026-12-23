import KRFRank.LineContact
import KRFRank.FormRange

/-! # Vertical errors induced by a symmetric quadratic test on the unit tangent bundle -/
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
    {C r ε : ℝ}

theorem pencil_perturbation {a b d k : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C) (hd : |d| ≤ 2*C)
    (he : 0 ≤ ε) (hr : |r| ≤ 1)
    (h : k / (1+r^2)^2 + ε*((a+r*d+r^2*b)/(1+r^2)) ≤ c + ε*a) :
    k ≤ (c+r*(-ε*d)+r^2*(4*C*ε))*(1+r^2)^2 := by
  have ht : 0 < 1+r^2 := by positivity
  have hc := (abs_nonneg a).trans ha
  have h₀ : r*d ≤ 2*C := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg d) hr).trans hd
  have h₁ : 0 ≤ 4*C*(1+r^2) - (a-b+r*d) := by
    linarith only [h₀,(abs_le.mp ha).2,(abs_le.mp hb).1,mul_nonneg hc (sq_nonneg r)]
  have h₂ := mul_nonneg (mul_nonneg (sq_nonneg r) (mul_nonneg he ht.le)) h₁
  field_simp at h
  linarith only [h,h₂]

omit [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] [I.Boundaryless] in
theorem quadratic_pencil (B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2)
    (u v : TangentSpace I x) (r : ℝ) :
    formAt B x (u+r • v) (u+r • v) =
      formAt B x u u + r*(formAt B x u v + formAt B x v u) + r^2*formAt B x v v := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

omit [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] [I.Boundaryless] in
theorem quadratic_cross (hC : ∀ w, |formAt B x w w| ≤ C*g.inner x w w)
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1) (ho : g.inner x u v = 0) :
    |formAt B x u v + formAt B x v u| ≤ 2*C := by
  have ha := hC (u+(1:ℝ) • v)
  have hb := hC (u+(-1:ℝ) • v)
  rw [pencil_norm hu hv ho,quadratic_pencil] at ha hb
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]


end AncientKRF.TwoPlanes
end

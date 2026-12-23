import KRFRank.QuadraticPencil
import KRFRank.ContactReaction

/-! # A quadratic test with a convex scalar correction -/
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

def boost (K b z : ℝ) : ℝ := Real.exp (K*(z-b))

def slope (K b z : ℝ) : ℝ := K * boost K b z

theorem boost_support (K a z b : ℝ) :
    boost K b a + slope K b a * (z-a) ≤ boost K b z := by
  unfold slope boost
  calc
    _ = Real.exp (K*(a-b)) * (K*(z-a)+1) := by ring
    _ ≤ Real.exp (K*(a-b)) * Real.exp (K*(z-a)) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

structure TestContact (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    (B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2)
    {x : M} (u : TangentSpace I x) (ε K b : ℝ) : Prop where
  unit : g.inner x u u = 1
  pos : 0 < ε
  slope_pos : 0 < slope K b (formAt B x u u)
  upper : ∀ y : M, ∀ z, g.inner y z z = 1 →
    bisec (paperRm g y) (J y) z z + ε*boost K b (formAt B y z z) ≤
      bisec (paperRm g x) (J x) u u + ε*boost K b (formAt B x u u)

namespace TestContact
variable (h : TestContact g J B u ε K b)
include h

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] in
theorem support (w : TangentSpace I x) (hw : g.inner x w w = 1) :
    let δ := ε*slope K b (formAt B x u u)
    bisec (paperRm g x) (J x) w w + δ * formAt B x w w ≤
      bisec (paperRm g x) (J x) u u + δ * formAt B x u u := by
  dsimp only
  linarith only [h.upper x w hw,mul_le_mul_of_nonneg_left
    (boost_support K (formAt B x u u) (formAt B x w w) b) h.pos.le]

omit [BoundarylessManifold I M] in
theorem support_quot (hk : IsKahler g J) (w : TangentSpace I x) (hw : w ≠ 0) :
    let δ := ε*slope K b (formAt B x u u)
    bisec (paperRm g x) (J x) w w / (g.inner x w w)^2 + δ * (formAt B x w w / g.inner x w w) ≤
      bisec (paperRm g x) (J x) u u + δ * formAt B x u u := by
  dsimp only
  obtain ⟨a,_,ha⟩ := unit_scale hw g
  have h₀ : a^2*g.inner x w w = 1 := by simpa [pow_two,mul_assoc] using ha
  have ht := h.support _ ha
  rw [(hk.identities x).hol_scale (paperRm_smul g x)] at ht
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at ht
  apply le_trans _ ht
  have hp := g.pos x w hw
  have h₁ := (eq_div_iff hp.ne').mpr h₀
  rw [show a^4 = (1/g.inner x w w)^2 by rw [← h₁]; ring]
  rw [← mul_assoc a,(show a*a = 1 / g.inner x w w by rw [← h₁,pow_two])]
  exact le_of_eq (by field_simp)

end TestContact

end AncientKRF.TwoPlanes
end

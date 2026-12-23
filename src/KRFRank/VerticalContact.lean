import KRFRank.TestContact

/-! # A global quadratic bound and vertical contact at the perturbed maximum -/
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

omit [BoundarylessManifold I M] [CompleteSpace E] [I.Boundaryless] in
theorem form_global_bound [CompactSpace M] (g : SmoothRiemannianMetric I M)
    (B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : M, ∀ w, |formAt B x w w| ≤ C * g.inner x w w := by
  obtain ⟨C,hC⟩ := ((form_range B g).image continuous_abs).bddAbove
  refine ⟨max C 0,le_max_right _ _,fun y w => ?_⟩
  by_cases hn : w = 0
  · simp [hn]
  obtain ⟨a,ha,hw⟩ := unit_scale hn g
  have hu : |formAt B y (a • w) (a • w)| ≤ C :=
    hC ⟨_,mem_iUnion.mpr ⟨y,_,hw,rfl⟩,rfl⟩
  apply le_of_mul_le_mul_left _ (pow_pos ha 2)
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ha] at hu
  simp only [map_smul,smul_apply,smul_eq_mul] at hw
  calc
    _ = a*(a*|formAt B y w w|) := by ring
    _ ≤ max C 0 := hu.trans (le_max_left _ _)
    _ = max C 0 * (a*(a*g.inner y w w)) := by rw [hw,mul_one]
    _ = _ := by ring

omit [BoundarylessManifold I M] in
theorem TestContact.vertical (h : TestContact g J B u ε K b)
    (hk : IsKahler g J) (hb : NonnegBK (paperRm g x) (J x))
    (hc : 0 ≤ C) (hC : ∀ w, |formAt B x w w| ≤ C*g.inner x w w) :
    LineContact g J u (bisec (paperRm g x) (J x) u u)
      (4*C*(ε*slope K b (formAt B x u u))) := by
  let δ := ε * slope K b (formAt B x u u)
  have hp : 0 < δ := mul_pos h.pos h.slope_pos
  refine ⟨hk,hb,h.unit,rfl,mul_nonneg (by positivity) hp.le,?_⟩
  intro v hv ho
  have h₀ := hC u
  have h₁ := hC v
  rw [h.unit,mul_one] at h₀
  rw [hv,mul_one] at h₁
  have hd := quadratic_cross hC h.unit hv ho
  refine ⟨-δ*(formAt B x u v+formAt B x v u),?_,?_⟩
  · rw [abs_mul,abs_neg,abs_of_pos hp,mul_comm δ]
    exact mul_le_mul_of_nonneg_right (by linarith only [hd,hc]) hp.le
  filter_upwards [continuousAt_id.abs.eventually
    (Iio_mem_nhds (show |id (0:ℝ)| < 1 by simp))] with r hr
  have hr' : |r| < 1 := hr
  have hn : u+r • v ≠ 0 := by
    intro he
    have hh := pencil_norm h.unit hv ho r
    rw [he,map_zero] at hh
    change 0 = _ at hh
    linarith only [hh,sq_nonneg r]
  have ht := h.support_quot hk _ hn
  rw [pencil_norm h.unit hv ho,quadratic_pencil] at ht
  exact pencil_perturbation h₀ h₁ hd hp.le hr'.le ht


end AncientKRF.TwoPlanes
end

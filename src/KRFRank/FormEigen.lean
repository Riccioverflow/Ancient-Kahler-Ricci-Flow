import KRFRank.FormRange
import KRFRank.RicciDiagonal

/-! # An extremizing direction of a symmetric form is an eigenvector -/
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
local notation "TF" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)


open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
local notation "Fn" => C^∞⟮I,M;ℝ⟯


variable {A : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ} {c : ℝ}

omit [I.Boundaryless] [CompleteSpace E] [BoundarylessManifold I M] [T2Space M]
    [FiniteDimensional ℝ E] in
theorem form_upper (hb : ∀ z, g.inner x z z = 1 → A z z ≤ c)
    (w : TangentSpace I x) : A w w ≤ c * g.inner x w w := by
  by_cases hw : w = 0
  · simp [hw]
  obtain ⟨r,hr,h⟩ := unit_scale hw g
  have h₁ := hb _ h
  simp only [map_smul,smul_apply,LinearMap.smul_apply,smul_eq_mul] at h h₁
  apply le_of_mul_le_mul_left _ hr
  apply le_of_mul_le_mul_left _ hr
  rw [mul_left_comm r c,mul_left_comm r c,h,mul_one]
  exact h₁

omit [I.Boundaryless] [CompleteSpace E] [BoundarylessManifold I M] [T2Space M]
    [FiniteDimensional ℝ E] in
theorem form_eigen (hs : ∀ w z, A w z = A z w) (hu : g.inner x u u = 1) (hm : A u u = c)
    (hb : ∀ z, g.inner x z z = 1 → A z z ≤ c)
    (w : TangentSpace I x) : A u w = c * g.inner x u w := by
  have h (r : ℝ) : 0 ≤ (0:ℝ) * (r*r) +
      2 * (c * g.inner x u w - A u w) * r +
      (c * g.inner x w w - A w w) := by
    have hi := form_upper hb (r • u + w)
    simp only [map_add,map_smul,add_apply,smul_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hu,hm,g.symm x w u,
      hs w u] at hi
    linarith only [hi]
  have hh := discrim_le_zero h
  unfold discrim at hh
  have hh' : (2 * (c * g.inner x u w - A u w))^2 = 0 := by
    exact le_antisymm (by linarith only [hh]) (sq_nonneg _)
  linarith only [sq_eq_zero_iff.mp hh']


omit [I.Boundaryless] [CompleteSpace E] [BoundarylessManifold I M] [T2Space M]
    [FiniteDimensional ℝ E] in
theorem form_min_eigen (hs : ∀ w z, A w z = A z w)
    (hu : g.inner x u u = 1) (hm : A u u = c)
    (hb : ∀ z, g.inner x z z = 1 → c ≤ A z z)
    (w : TangentSpace I x) : A w u = c * g.inner x u w := by
  have he := form_eigen (A := -A) (c := -c) (fun w z => congrArg Neg.neg (hs w z))
    hu (congrArg Neg.neg hm) (fun z hz => neg_le_neg (hb z hz)) w
  change - A u w = _ at he
  rw [hs]
  linarith only [he]

variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}

omit [I.Boundaryless] [CompleteSpace E] [BoundarylessManifold I M] [T2Space M] in
theorem form_zero_of_unit (hs : ∀ w z, B x (vec2 w z) = B x (vec2 z w))
    (hz : ∀ z, g.inner x z z = 1 → B x (vec2 z z) = 0) : B x = 0 := by
  apply tensor0SSpace_ext 2 x
  intro z
  have hz' : z = vec2 (I := I) (z 0) (z 1) := by funext i; fin_cases i <;> rfl
  rw [hz',zero_apply,← formAt_apply]
  by_cases h : z 0 = 0
  · simp [h]
  obtain ⟨r,hr,hu⟩ := unit_scale h g
  have he := form_eigen (A := formAt B x) hs hu (hz _ hu) (fun a ha => (hz a ha).le) (z 1)
  rw [zero_mul,map_smul,LinearMap.smul_apply,smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left hr.ne'

end AncientKRF.TwoPlanes
end

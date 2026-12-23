import KRFRank.EinsteinBisection
import KRFRank.ParallelRepresentative

/-! # Parallel Hermitian forms at a point of positive orthogonal bisectional curvature -/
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


open RicciIdentity.Tensor0S
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}


def OrthogonalPositiveAt (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (x : M) : Prop :=
  ∀ a b, g.inner x a a = 1 → g.inner x b b = 1 → g.inner x a b = 0 →
    g.inner x (J x a) b = 0 → 0 < bisec (paperRm g x) (J x) a b

omit [BoundarylessManifold I M] in
theorem OrthogonalPositiveAt.eigen_equal (h : OrthogonalPositiveAt g J x) (hk : IsKahler g J)
    (hs : ∀ z w, B x (vec2 z w) = B x (vec2 w z))
    (hj : ∀ z w, B x (vec2 (J x z) (J x w)) = B x (vec2 z w))
    (hp : ∀ y, metricNabla0S g B y = 0) {c d : ℝ}
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1)
    (ha : ∀ z, B x (vec2 u z) = c * g.inner x u z)
    (hb : ∀ z, B x (vec2 v z) = d * g.inner x v z) : c = d := by
  by_contra hn
  have hz (w) (hw : ∀ z, B x (vec2 w z) = c * g.inner x w z) : g.inner x w v = 0 := by
    have ht := hs w v
    rw [hw,hb,g.symm x v w] at ht
    exact (mul_eq_zero.mp ((sub_mul c d _).trans (sub_eq_zero.mpr ht))).resolve_left
      (sub_ne_zero.mpr hn)
  have hb' := form_rotate_eigen hk hj hb
  have hc (z) : B x (vec2 z u) = c * g.inner x u z := (hs z u).trans (ha z)
  have h₁ := form_commutator hk hc hb
  have h₂ := form_commutator hk hc hb'
  have h₀ : metricNabla0S g (metricNabla0S g B) = 0 := by
    have hq : metricNabla0S g B = 0 := DFunLike.ext _ _ hp
    simpa only [zero_smul,hq] using metricNabla0S_smul g 0 (metricNabla0S g B)
  simp only [h₀,ContMDiffSection.coe_zero,Pi.zero_apply,Tensor0SSpace.zero_apply,sub_zero] at h₁ h₂
  have he := h _ _ hu hv (hz u ha) (hz _ (form_rotate_eigen hk hj ha))
  have he' : (d-c) * bisec (paperRm g x) (J x) u v = 0 := by
    rw [(hk.identities x).b_sectional,mul_add,← h₁,← h₂,zero_add]
  exact hn (sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_right he.ne')).symm


end AncientKRF.TwoPlanes
end

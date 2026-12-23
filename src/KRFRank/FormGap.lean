import KRFRank.FormBochner
import KRFRank.FormEigen

/-! # Comparison of extrema on a pair of complex lines -/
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

variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2} {c d : ℝ}


omit [BoundarylessManifold I M] [I.Boundaryless] [CompleteSpace E] [T2Space M] in
theorem Adapted.form_trace {e : Fin 4 → TangentSpace I x} (he : Adapted g J x e)
    (hd : Module.finrank ℝ E = 4)
    (hj : ∀ z, B x (vec2 (J x z) (J x z)) = B x (vec2 z z)) :
    metricTracePair0SAt g (B x) = 2 * (B x (vec2 (e 0) (e 0)) + B x (vec2 (e 2) (e 2))) := by
  obtain ⟨b,rfl⟩ := he.basis hd
  have hi := metricInverseInBasis_identity_of_orthonormal g b he.orth
  rw [metricTracePair0SAt_eq_sum_basis g b _ hi]
  have hh : (∑ i, ∑ j, identityInvMetric i j * B x (vec2 (b i) (b j))) =
      ∑ i, B x (vec2 (b i) (b i)) := by
    simp [identityInvMetric,diagonalInvMetric,ite_mul]
  rw [hh,Fin.sum_univ_four,he.first,he.second,hj,hj]
  ring

omit [BoundarylessManifold I M] [I.Boundaryless] [CompleteSpace E] [T2Space M] in
theorem form_lower (hk : IsKahler g J) (hd : Module.finrank ℝ E = 4)
    (hj : ∀ z, B x (vec2 (J x z) (J x z)) = B x (vec2 z z))
    (ht : metricTracePair0SAt g (B x) = 0)
    (hb : ∀ z, g.inner x z z = 1 → B x (vec2 z z) ≤ d)
    (hu : g.inner x u u = 1) : -d ≤ B x (vec2 u u) := by
  obtain ⟨w,he⟩ := extend_unit hk hd hu
  have heq : metricTracePair0SAt g (B x) = 2 * (B x (vec2 u u) + B x (vec2 w w)) :=
    he.form_trace hd hj
  have hw : g.inner x w w = 1 := by simpa using he.orth 2 2
  linarith only [heq,ht,hb w hw]

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

omit [BoundarylessManifold I M] in
theorem FormClosed.gap (h : FormClosed g J B) (hk : IsKahler g J)
    (hc : RiemannianMetricComplete g)
    (hs : ∀ a b, B x (vec2 a b) = B x (vec2 b a))
    (hj : ∀ z, B x (vec2 (J x z) (J x z)) = B x (vec2 z z))
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1)
    (hu' : B x (vec2 u u) = c) (hv' : B x (vec2 v v) = d)
    (hl : ∀ y : M, ∀ z, g.inner y z z = 1 → c ≤ B y (vec2 z z))
    (hr : ∀ y : M, ∀ z, g.inner y z z = 1 → B y (vec2 z z) ≤ d) :
    2 * (d-c) * bisec (paperRm g x) (J x) v u ≤ 0 := by
  have he := h.bochner (u := u) (v := v) (c := c) (d := d) hk hc
    (form_min_eigen (A := formAt B x) hs hu hu' (hl x))
    (form_min_eigen (A := formAt B x) hs ((hk.orthogonal x u u).trans hu)
      ((hj u).trans hu') (hl x))
    (form_eigen (A := formAt B x) hs hv hv' (hr x))
    (form_eigen (A := formAt B x) hs ((hk.orthogonal x v v).trans hv)
      ((hj v).trans hv') (hr x))
  have h₁ := form_min_hessian hk hc hu hu' hl
  have h₂ := form_max_hessian hk hc hv hv' hr
  linarith only [he,h₁ v,h₁ (J x v),h₂ u,h₂ (J x u)]

end AncientKRF.TwoPlanes
end

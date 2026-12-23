import KRFExperiment.Pinching
import KRFExperiment.Models
import DifferentialGeometry.Geometry.Metric.Euclidean.Curvature

/-!
# A geometric sign test in real dimension two

At a point of a surface choose an orthonormal basis and turn it by a quarter
turn. No orientation of the entire surface is needed for this local test.
-/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

namespace AncientKRF
namespace Plane

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

def turn (c : U ≃ₗ[ℝ] V) : U →ₗ[ℝ] U :=
  c.symm.toLinearMap.comp (rotation.comp c.toLinearMap)

theorem coord_turn (c : U ≃ₗ[ℝ] V) (v : U) : c (turn c v) = rotation (c v) :=
  c.apply_symm_apply _

theorem transport_identities {T : U → U → U → U → ℝ} (c : U ≃ₗ[ℝ] V) (k : ℝ)
    (ht : ∀ u v z w, T u v z w = tensor k (c u) (c v) (c z) (c w)) :
    KahlerIdentities T (turn c) := by
  have h := identities k
  constructor
  · intro u
    apply c.injective
    rw [coord_turn, coord_turn, h.square, map_neg]
  · intro u v z w y
    rw [ht, map_add, h.add, ht, ht]
  · intro u v z w
    rw [ht, ht]
    exact h.skew _ _ _ _
  · intro u v z w
    rw [ht, ht]
    exact h.pair _ _ _ _
  · intro u v z w
    rw [ht, ht, ht]
    exact h.cyclic _ _ _ _
  · intro u v z w
    rw [ht, ht, coord_turn, coord_turn, h.invariant]

theorem transport_sign {T : U → U → U → U → ℝ} (c : U ≃ₗ[ℝ] V) (k : ℝ)
    (ht : ∀ u v z w, T u v z w = tensor k (c u) (c v) (c z) (c w)) :
    ComplexBK T (turn c) ↔ 0 ≤ k := by
  rw [complexBK_iff (transport_identities c k ht), ← sign_test k, complexBK_iff (identities k)]
  have eq (x y : U) : bisec T (turn c) x y = bisec (tensor k) rotation (c x) (c y) := by
    unfold bisec
    rw [ht, coord_turn, coord_turn]
  constructor
  · intro h u v
    simpa only [eq, c.apply_symm_apply] using h (c.symm u) (c.symm v)
  · intro h u v
    rw [eq]
    exact h _ _

end Plane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- A two-dimensional space form with the convention used by the paper. -/
def SurfaceCurvatureAt (g : SmoothRiemannianMetric I M) (x : M) (k : ℝ) : Prop :=
  ∀ u v z w : TangentSpace I x, paperRm g x u v z w =
    k * (g.inner x u z * g.inner x v w - g.inner x u w * g.inner x v z)

theorem surface_sign (dim : Module.finrank ℝ E = 2)
    {g : SmoothRiemannianMetric I M} {x : M} {k : ℝ} (hs : SurfaceCurvatureAt g x k) :
    ∃ L : TangentSpace I x →ₗ[ℝ] TangentSpace I x,
      (∀ u, L (L u) = -u) ∧ (∀ u v, g.inner x (L u) (L v) = g.inner x u v) ∧
      (ComplexBK (paperRm g x) L ↔ 0 ≤ k) ∧
      (0 ≤ k → 0 ≤ metricScalarAt g x ∧ rmNorm g x ≤ 8 * metricScalarAt g x) := by
  have hb := exists_orthonormal_basis g x
  have dim' : Module.finrank ℝ (TangentSpace I x) = 2 := dim
  rw [dim'] at hb
  obtain ⟨b,hb⟩ := hb
  let c := b.equivFun.trans (LinearEquiv.finTwoArrow ℝ ℝ)
  have dot (u v : TangentSpace I x) :
      g.inner x u v = (c u).1 * (c v).1 + (c u).2 * (c v).2 := by
    have q := congrArg₂ (fun a d => g.inner x a d) (b.sum_equivFun u) (b.sum_equivFun v)
    change g.inner x u v =
      b.equivFun u 0 * b.equivFun v 0 + b.equivFun u 1 * b.equivFun v 1
    refine q.symm.trans ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp [hb, smul_eq_mul]
  have ht (u v z w : TangentSpace I x) :
      paperRm g x u v z w = Plane.tensor k (c u) (c v) (c z) (c w) := by
    rw [hs]
    simp only [dot, Plane.tensor, Plane.det]
    ring
  have alg := Plane.transport_identities c k ht
  have sign := Plane.transport_sign c k ht
  have orth (u v : TangentSpace I x) :
      g.inner x (Plane.turn c u) (Plane.turn c v) = g.inner x u v := by
    rw [dot, dot u v, Plane.coord_turn, Plane.coord_turn]
    simp [Plane.rotation]
    ring
  refine ⟨_,alg.square,orth,sign,fun hk => ?_⟩
  have main := pointwise_of_identities g x (Plane.turn c) orth alg (sign.mpr hk)
  rw [dim] at main
  norm_num at main
  exact main

theorem flat_complex_line (x : ℂ) :
    ∃ L : TangentSpace 𝓘(ℝ, ℂ) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) x,
      ComplexBK (paperRm euclideanMetric x) L ∧
      metricScalarAt euclideanMetric x = 0 ∧ rmNorm euclideanMetric x = 0 := by
  have hs : SurfaceCurvatureAt euclideanMetric x 0 := by
    intro u v z w
    simp [paperRm, euclideanMetric_metricRm04At_eq_zero]
  obtain ⟨L,_,_,sign,pos⟩ := surface_sign Complex.finrank_real_complex hs
  have h0 := euclideanMetric_scalarCurvature x
  have h := (pos le_rfl).2
  rw [h0, mul_zero] at h
  exact ⟨L,sign.mpr le_rfl,h0,le_antisymm h (Real.sqrt_nonneg _)⟩

end AncientKRF
end

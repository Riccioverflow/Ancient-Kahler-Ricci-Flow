import KRFHarnack.Normal

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

open Harnack

theorem IsKahler.nablaRm_invariant (h : IsKahler g J) (x : M)
    (d a b c f : TangentSpace I x) :
    totalNabla0SFun 4 (metricCov g) (metricRm04 g) x (vec5 d a b (J x c) (J x f)) =
      totalNabla0SFun 4 (metricCov g) (metricRm04 g) x (vec5 d a b c f) := by
  obtain ⟨D,hd,_⟩ := TensorNabla.exists_cov_zero_at_apply (metricCov g) x d
  obtain ⟨A,ha,hA⟩ := TensorNabla.exists_cov_zero_at_apply (metricCov g) x a
  obtain ⟨B,hb,hB⟩ := TensorNabla.exists_cov_zero_at_apply (metricCov g) x b
  obtain ⟨C,hc,hC⟩ := TensorNabla.exists_cov_zero_at_apply (metricCov g) x c
  obtain ⟨F,hf,hF⟩ := TensorNabla.exists_cov_zero_at_apply (metricCov g) x f
  subst d a b c f
  let R : VF I M → VF I M := fun V =>
    ⟨fun p => J p (V p), h.smooth V V.contMDiff⟩
  have rotate (V : VF I M) (hv : Normal g x V) : Normal g x (R V) := by
    intro W
    exact (h.parallel V V.contMDiff x (W x)).trans ((congrArg (J x) (hv W)).trans (map_zero _))
  have inv (p : M) : metricRm04StandardAt g p (A p) (B p) (R C p) (R F p) =
      metricRm04StandardAt g p (A p) (B p) (C p) (F p) := by
    change metricRm04StandardAt g p (A p) (B p) (J p (C p)) (J p (F p)) = _
    rw [eq_inner_riem, eq_inner_riem, h.commute, h.orthogonal]
  refine (normal_eval g x D A B (R C) (R F) hA hB (rotate C hC) (rotate F hF)).trans ?_
  rw [normal_eval g x D A B C F hA hB hC hF,funext inv]

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

theorem IsKahler.hamiltonP_invariant (h : IsKahler g J) (x : M)
    (a b c : TangentSpace I x) :
    hamiltonPAt g x (vec3 (J x a) (J x b) c) = hamiltonPAt g x (vec3 a b c) := by
  let e := smoothOrthoFrameBasis g x
  have orth (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (e i) (e j) = if i = j then 1 else 0 := by
    simp only [e, smoothOrthoFrameBasis_apply]
    have : NeZero (Module.finrank ℝ E) :=
      ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  have hi := metricInverseInBasis_identity_of_orthonormal g e orth
  rw [← metric_curvature_divergence_eq_hamiltonPAt g e _ hi,
      ← metric_curvature_divergence_eq_hamiltonPAt g e _ hi]
  simp only [h.nablaRm_invariant]

end AncientKRF

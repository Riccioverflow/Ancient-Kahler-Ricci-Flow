import KRFExperiment.Geometry

/-!
# The pointwise estimate following revised Definition 3.1

Everything in the theorem statement is taken from the metric, the
parallel complex structure and the complex bisectional curvature.
No trace, sectional, norm, or real curvature estimates are hypotheses.
-/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- The two frames may be chosen independently. -/
theorem mixedTrace_metric (g : SmoothRiemannianMetric I M) (x : M)
    (e f : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hf : ∀ i j, g.inner x (f i) (f j) = if i = j then 1 else 0) :
    mixedTrace (paperRm g x) e f = metricScalarAt g x := by
  have A := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  rw [metricScalar_eq_scal, scalarCurv_eq_orthonormal_trace g x e he]
  unfold mixedTrace
  apply Finset.sum_congr rfl
  intro i _
  rw [ricciTensor_eq_orthonormal_trace g x (e i) (e i) f hf]
  apply Finset.sum_congr rfl
  intro j _
  have flip : metricRm04StandardAt g x (f j) (e i) (e i) (f j) =
      -metricRm04StandardAt g x (e i) (f j) (e i) (f j) := A.anti_first _ _ _ _
  unfold paperRm
  rw [← flip, eq_inner_riem]
  exact g.symm x _ _

def rmNorm (g : SmoothRiemannianMetric I M) (x : M) : ℝ :=
  Real.sqrt (FiberMetric.normSq0S g x 4 (metricRm04At g x))

variable {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

/-- The pointwise version also applies to a single tangent space equipped
with a compatible orthogonal complex structure. -/
theorem pointwise_of_identities (g : SmoothRiemannianMetric I M) (x : M)
    (L : TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (orthogonal : ∀ u v, g.inner x (L u) (L v) = g.inner x u v)
    (alg : KahlerIdentities (paperRm g x) L) (bk : ComplexBK (paperRm g x) L) :
    0 ≤ metricScalarAt g x ∧
    rmNorm g x ≤ 2 * (Module.finrank ℝ E : ℝ)^2 * metricScalarAt g x := by
  let e := smoothOrthoFrameBasis g x
  have orth (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (e i) (e j) = if i = j then 1 else 0 := by
    simp only [e, smoothOrthoFrameBasis_apply]
    have : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  have orthJ (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (L (e i)) (L (e j)) = if i = j then 1 else 0 :=
    (orthogonal _ _).trans (orth i j)
  have realBK := (complexBK_iff alg).mp bk
  have tr := trace_bisections alg e (mixedTrace_metric g x e e orth orth)
    (mixedTrace_metric g x e (L ∘ e) orth orthJ)
  have hr := scalar_nonneg realBK e tr
  refine ⟨hr, bound_of_squared hr ?_⟩
  have components (m : Fin 4 → Fin (Module.finrank ℝ E)) :
      |metricRm04At g x (fun p => e (m p))| ≤ 2 * metricScalarAt g x := by
    have w : (fun p => e (m p)) = vec4 (I := I) (e (m 0)) (e (m 1)) (e (m 2)) (e (m 3)) := by
      funext i
      fin_cases i <;> rfl
    rw [w]
    have u := real_component_bound alg realBK e tr (m 0) (m 1) (m 2) (m 3)
    unfold paperRm at u
    rw [abs_neg] at u
    exact u
  have bound := normSq0S_le_card_of_orthonormal_component_bound
    (I := I) g e orth (metricRm04At g x) (2 * metricScalarAt g x) components
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using bound

/-- The constant 2n² is sufficient. Here n is the real dimension. -/
theorem pointwise_pinching (h : IsKahler g J) (x : M) (bk : BKAt g J x) :
    0 ≤ metricScalarAt g x ∧
    rmNorm g x ≤ 2 * (Module.finrank ℝ E : ℝ)^2 * metricScalarAt g x := by
  exact pointwise_of_identities g x (J x) (h.orthogonal x) (h.identities x) bk

theorem pinching_complex_dim {m : ℕ} (dim : Module.finrank ℝ E = 2*m)
    (h : IsKahler g J) (x : M) (bk : BKAt g J x) :
    rmNorm g x ≤ 8 * (m : ℝ)^2 * metricScalarAt g x := by
  have h0 := (pointwise_pinching h x bk).2
  rw [dim, Nat.cast_mul, Nat.cast_ofNat] at h0
  exact h0.trans (le_of_eq (by ring))

end AncientKRF
end

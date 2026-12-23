import KRFSplitting.Lower

/-!
# Covariant derivative and Laplacian of a lowered endomorphism

The normal-section argument follows the exterior-power versions in
DifferentialGeometry/Geometry/Connection/{MetricCompatibility,Laplacian}/
ExteriorEndomorphism.lean (Apache-2.0). Here the vector bundle is arbitrary.
-/
noncomputable section
open Bundle Manifold CovariantDerivative
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.HomBundle.General
open scoped Bundle Manifold ContDiff RealInnerProductSpace
namespace AncientKRF.Lowering
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 1 F V]

variable {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  (hc : cov.IsMetricCompatible)

include hc

omit [ContMDiffCovariantDerivative cov ∞] in
theorem lower_derivative (A : ∀ x, V x →L[ℝ] V x)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) 1
      (fun x => TotalSpace.mk' (F →L[ℝ] F) x (A x)))
    (x : M) (X : TangentSpace I x) :
    (cov.multilinear 2) (fun y => lower (A y)) x X =
      lower (homBundleCovariantDerivativeGen I M F V F V cov cov A x X) := by
  have hd := (hA x).mdifferentiableAt one_ne_zero
  have ht := smooth_lower A hA
  apply ContinuousMultilinearMap.ext
  intro v
  choose W hw hDw using fun i : Fin 2 =>
    exists_section_with_value_and_covariantDerivative_zero cov x (v i)
  have hmd (i : Fin 2) := (W i).mdifferentiableAt (x := x)
  have hz (i : Fin 2) : cov (W i) x X = 0 := by
    rw [hDw]
    rfl
  obtain ⟨Z, hZ⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x X
  have hD := homBundleCovariantDerivativeGen_apply_of_mdifferentiableAt I M F V F V
    cov cov A hd Z.mdifferentiableAt (hmd 0)
  have hi := hc.mvfderiv_inner_eq Z (hd.clm_bundle_apply (hmd 0)) (hmd 1)
  rw [hZ, hz, map_zero, sub_zero] at hD
  simp only [hZ, hz, inner_zero_right, add_zero, ← hD] at hi
  have hv : (fun i => W i x) = v := funext hw
  rw [← hv, multilinear_apply cov 2 (fun i y => W i y)
    ((ht x).mdifferentiableAt one_ne_zero) hmd]
  simp only [hz, ContinuousMultilinearMap.map_coord_zero _ _ (Function.update_self _ _ _),
    Finset.sum_const_zero, sub_zero, lower_eval]
  exact hi

theorem lower_laplacian (g : SmoothRiemannianMetric I M) (A : ∀ x, V x →L[ℝ] V x)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) 2
      (fun x => TotalSpace.mk' (F →L[ℝ] F) x (A x))) (x : M) :
    rawBundleConnLap g (cov.multilinear 2) (fun y => lower (A y)) x =
      lower (rawBundleEndomorphismConnLap g cov A x) := by
  let D := homBundleCovariantDerivativeGen I M F V F V cov cov
  let hD : ContMDiffCovariantDerivative D ∞ := inferInstance
  exact rawBundleConnLap_map
    (F := F →L[ℝ] F) (V := fun y => V y →L[ℝ] V y)
    (G := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => F) ℝ)
    (W := Bundle.continuousMultilinearMap ℝ 2 F V)
    D hD (cov.multilinear 2) (fun _ => lowerLinear)
    (fun S hS y Z => lower_derivative hc S hS y Z) g A hA x

end AncientKRF.Lowering

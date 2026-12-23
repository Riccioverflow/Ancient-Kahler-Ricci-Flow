import KRFStrong.Directional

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

namespace Harnack.Strong
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets DifferentialGeometry.Analysis.Calculus
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family
open CovariantDerivative Realization
open scoped RealInnerProductSpace
open RankMP

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] in
theorem scalar_id (cov : CovariantDerivative I F V)
    {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f x)
    (z : TangentSpace I x) :
    HomBundle.General.homBundleCovariantDerivativeGen I M F V F V cov cov
      (fun y => f y • ContinuousLinearMap.id ℝ (V y)) x z =
    mvfderiv (I := I) f x z • ContinuousLinearMap.id ℝ (V x) := by
  let D := HomBundle.General.homBundleCovariantDerivativeGen I M F V F V cov cov
  let B : Cₛ^∞⟮I; F →L[ℝ] F, (fun y => V y →L[ℝ] V y)⟯ :=
    ⟨fun y => ContinuousLinearMap.id ℝ (V y), contMDiff_id.clm_bundle_id⟩
  have b : D B = 0 := homBundleCovariantDerivativeGen_id cov
  have a := D.isCovariantDerivativeOn.leibniz (hx := Set.mem_univ x)
    (B.contMDiff.mdifferentiableAt (by simp)) hf
  rw [b] at a
  change D (f • ⇑B) x z = _
  rw [a]
  simp only [Pi.zero_apply,smul_zero,zero_add,ContinuousLinearMap.smulRight_apply]
  rfl

variable [NeZero (Module.finrank ℝ E)]

omit [CompleteSpace E] in
theorem scalar_end_lap (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (x : M) :
    rawBundleEndomorphismConnLap g cov
        (fun y => f y • ContinuousLinearMap.id ℝ (V y)) x =
      laplacian (metricCov g) g f x • ContinuousLinearMap.id ℝ (V x) := by
  rw [← scalar_lap g hf,Finset.sum_smul,rawBundleEndomorphismConnLap,rawBundleConnLap_def]
  apply Finset.sum_congr rfl
  intro i _
  let X := smoothOrthoFrame g x i
  let D := HomBundle.General.homBundleCovariantDerivativeGen I M F V F V cov cov
  have h : covApply D X (fun y => f y • ContinuousLinearMap.id ℝ (V y)) =
      (fun y => mvfderiv (I := I) f y (X y) • ContinuousLinearMap.id ℝ (V y)) :=
    funext fun _ => scalar_id cov (hf.mdifferentiableAt (by simp)) _
  have d := (Realization.contMDiffAt_mvfderiv_apply isOpen_univ (mem_univ x)
    hf.contMDiffOn (smoothOrthoFrame_smooth g x i).contMDiffOn).mdifferentiableAt (by simp)
  dsimp only [D,X] at h
  rw [h,scalar_id cov d,scalar_id cov (hf.mdifferentiableAt (by simp)),sub_smul]
  rfl


end Harnack.Strong
end AncientKRF

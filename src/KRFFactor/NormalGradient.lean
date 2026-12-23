import KRFFactor.LeviNatural
import Mathlib.Geometry.Manifold.BumpFunction

/-! # Every normal vector is a gradient of a function on the base -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.DifferentialForm (ofCotangent exteriorDerivative exteriorDerivative_ofCotangent_apply)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

namespace AncientKRF.Factor
set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M}
  {J : TangentJ I M}

open Sphere
variable [I.Boundaryless] {f : M → ℝ}
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {X : Type*} [TopologicalSpace X] [ChartedSpace D X] [IsManifold 𝓘(ℝ,D) ∞ X]
  [T2Space X] {pr : M → X}

local notation "I₂" => 𝓘(ℝ,D)

theorem realize_covector (x : X) (L : TangentSpace I₂ x →L[ℝ] ℝ) :
    ∃ f : X → ℝ, ContMDiff I₂ 𝓘(ℝ,ℝ) ∞ f ∧ mvfderiv (I := I₂) f x = L := by
  obtain ⟨b⟩ := (inferInstance : Nonempty (SmoothBumpFunction I₂ x))
  let c := extChartAt I₂ x
  let T : TangentSpace I₂ x →L[ℝ] D := mfderiv I₂ 𝓘(ℝ,D) c x
  have ht : T.IsInvertible := isInvertible_mfderiv_extChartAt (mem_extChartAt_source x)
  let A := L.comp T.inverse
  have hc : ContMDiffOn I₂ 𝓘(ℝ,D) ∞ c (chartAt D x).source :=
    fun _ hy => (contMDiffAt_extChartAt' hy).contMDiffWithinAt
  have hu : ContMDiffOn I₂ 𝓘(ℝ,ℝ) ∞ (A ∘ c) (chartAt D x).source :=
    A.contDiff.contMDiff.comp_contMDiffOn hc
  let f := fun y => b y • A (c y)
  refine ⟨f,b.contMDiff_smul hu,?_⟩
  have he : f =ᶠ[𝓝 x] A ∘ c := by
    filter_upwards [b.eventuallyEq_one] with y hy
    change b y • A (c y) = A (c y)
    rw [show b y = 1 from hy,one_smul]
  have hd : mvfderiv (I := I₂) f x = mvfderiv (I := I₂) (A ∘ c) x :=
    he.mfderiv_eq (I := I₂) (I' := 𝓘(ℝ,ℝ))
  rw [hd]
  apply ContinuousLinearMap.ext
  intro v
  rw [mvfderiv_comp_apply x A.differentiableAt.mdifferentiableAt
    (mdifferentiableAt_extChartAt (mem_chart_source D x)),mvfderiv_eq_fderiv,A.fderiv]
  change L (T.inverse (T v)) = L v
  rw [ht.inverse_apply_eq.mpr rfl]

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] in
theorem normal_gradient (g : SmoothRiemannianMetric I M) (hpr : ContMDiff I I₂ ∞ pr)
    (x : M) (hs : Function.Surjective (mfderiv I I₂ pr x))
    (w : TangentSpace I x) (hw : ∀ v, mfderiv I I₂ pr x v = 0 → g.inner x v w = 0) :
    ∃ φ : X → ℝ, ContMDiff I₂ 𝓘(ℝ,ℝ) ∞ φ ∧ gradFun g (φ ∘ pr) x = w := by
  let P := (mfderiv I I₂ pr x).toLinearMap
  obtain ⟨s,hs'⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let L := (g.inner x w).comp s.toContinuousLinearMap
  obtain ⟨φ,hφ,hf⟩ := realize_covector (pr x) L
  refine ⟨φ,hφ,?_⟩
  apply LeviCivita.Koszul.eq_of_inner_eq g (x := x)
  intro v
  rw [gradFun_metricDual_mvfderiv,mvfderiv_comp_apply x
    (hφ.mdifferentiableAt (by decide)) (hpr.mdifferentiableAt (by decide)),hf]
  have h₁ : P (s (P v)) = P v := DFunLike.congr_fun hs' (P v)
  have h₂ := hw (s (P v) - v) (show P (s (P v) - v) = 0 by rw [map_sub,h₁,sub_self])
  rw [g.symm x _ w,map_sub] at h₂
  exact sub_eq_zero.mp h₂

end AncientKRF.Factor
end

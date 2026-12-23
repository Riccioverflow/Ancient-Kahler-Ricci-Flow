import KRFRank.NormalMaximum
import DifferentialGeometry.Geometry.Connection.Realization.SmoothSectionsLocal
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # A second derivative test for an off-diagonal term bounded by a square root -/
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
open Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1800000


open TensorNabla.Iterated TensorNabla.Regularity
open HomBundle.General
variable {s : ℕ}

local notation "VF" => ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)
local notation "TF" => Field.Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)



open Set Filter
open scoped Topology

omit [CompleteSpace E] in
theorem square_flat (g : SmoothRiemannianMetric I M)
    (X : VF) (p : M) (hX : metricCov g X p = 0)
    {f l : M → ℝ} (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (hl : ContMDiff I 𝓘(ℝ,ℝ) ∞ l)
    (hf₀ : f p = 0) (hl₀ : l p = 0)
    (h₂ : mvfderiv (I := I) (fun y => mvfderiv (I := I) f y (X y)) p (X p) = 0)
    {C : ℝ} (hb : ∀ᶠ y in 𝓝 p, C * f y + (l y)^2 ≤ 0) :
    mvfderiv (I := I) l p (X p) = 0 := by
  let s := fun y => C * f y + l y * l y
  have hm : IsLocalMax s p := by
    filter_upwards [hb] with y hy
    simpa [s,hf₀,hl₀,sq] using hy
  have hs : ContMDiffAt I 𝓘(ℝ,ℝ) 2 s p :=
    (((contMDiff_const.mul hf).add (hl.mul hl)).contMDiffAt).of_le (by decide)
  have hσ : ContMDiffAt I (I.prod 𝓘(ℝ,ℝ)) 2 (T% s) p :=
    (contMDiffAt_section_iff (F := ℝ) (E := Bundle.Trivial M ℝ) p).mpr hs
  have h := hm.hessian_trivial_nonpos (metricCov g) hs BoundarylessManifold.isInteriorPoint (X p)
  rw [CovariantDerivative.hessian_apply_of_contMDiffAt (Y := ⇑X) _ (by infer_instance) _
    hσ (X.contMDiff.mdifferentiableAt (by simp)),hX,zero_apply,map_zero,sub_zero] at h
  let U := fun y => mvfderiv (I := I) f y (X y)
  let V := fun y => mvfderiv (I := I) l y (X y)
  have hu : MDifferentiableAt I 𝓘(ℝ,ℝ) U p :=
    (Realization.contMDiffAt_mvfderiv_apply isOpen_univ (mem_univ p)
      hf.contMDiffOn X.contMDiff.contMDiffOn).mdifferentiableAt (by simp)
  have hv : MDifferentiableAt I 𝓘(ℝ,ℝ) V p :=
    (Realization.contMDiffAt_mvfderiv_apply isOpen_univ (mem_univ p)
      hl.contMDiffOn X.contMDiff.contMDiffOn).mdifferentiableAt (by simp)
  have hl' := hl.mdifferentiable (by simp)
  have he : (fun y => mvfderiv (I := I) s y (X y)) =
      (fun y => C * U y) + (fun y => 2 * (l y * V y)) := by
    funext y
    have hf' := hf.mdifferentiable (by simp) y
    change mvfderiv (I := I) ((fun z => C * f z) + (fun z => l z * l z)) y (X y) = _
    have h₁ : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun z => C * f z) y := mdifferentiableAt_const.mul hf'
    have h₃ : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun z => l z * l z) y := (hl' y).mul (hl' y)
    rw [mvfderiv_add h₁ h₃,add_apply,
      mvfderiv_const_mul_apply C _ hf',Operator.mvfderiv_mul _ (hl' y) (hl' y)]
    simp only [Pi.add_apply,U,V]
    ring
  change mvfderiv (I := I) (fun y => mvfderiv (I := I) s y (X y)) p (X p) ≤ 0 at h
  change mvfderiv (I := I) U p (X p) = 0 at h₂
  have h₁ : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun y => C * U y) p := mdifferentiableAt_const.mul hu
  have h₃ : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun y => l y * V y) p := (hl' p).mul hv
  have h₄ : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun y => 2 * (l y * V y)) p :=
    mdifferentiableAt_const.mul h₃
  rw [he,mvfderiv_add h₁ h₄,add_apply,
    mvfderiv_const_mul_apply C _ hu,mvfderiv_const_mul_apply 2 _ h₃,
    Operator.mvfderiv_mul _ (hl' p) hv,h₂,hl₀] at h
  unfold V at h
  nlinarith only [h]

end AncientKRF.TwoPlanes
end

import FullKRF.LimitAssignment

/-! # Uniform threshold and scale estimates after matching the limiting tangent directions -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {κ b t : ℝ}
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

open Rigidity PointedFactor
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {m : ℕ} {Q T : ℕ → PointedModel.{u} n m κ}
    {D : ∀ i, MarkedFactors (Q i).H (Q i).J m}
    {E : ∀ i, MarkedFactors (T i).H (T i).J m}

namespace Aligned

variable {A : Aligned Q D} {C : Aligned T E} (F : A.Assignment C)

theorem scales (A : Aligned Q D) (j : Fin A.k) :
    Tendsto (fun i => (D i).s (A.idx i j)) atTop (𝓝 (A.L j).scalar) :=
  A.asFactorwise.scales j

theorem above {a : ℝ} (ha : 0 < a) (A : Aligned Q D) :
    ∀ᶠ i in atTop, ∀ j, a ≤ (D i).s (A.idx i j) → a ≤ (A.L j).scalar := by
  filter_upwards [A.asFactorwise.large ha] with i hi
  exact fun j hj => (hi j hj).1

theorem Assignment.ratios {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∀ᶠ i in atTop, ∀ j : A.Active, a ≤ (A.L j).scalar →
      a/2 ≤ (E i).s (C.idx i (F.f j)) ∧
        |(E i).s (C.idx i (F.f j)) / (D i).s (A.idx i j) - 1| < r := by
  refine eventually_all.mpr fun j => ?_
  by_cases h : a ≤ (A.L j).scalar
  · have ht := C.scales (F.f j)
    rw [← F.scale j] at ht
    have hr' := (ht.div (A.scales j) j.property)
    rw [div_self j.property] at hr'
    filter_upwards [ht.eventually (lt_mem_nhds (show a/2 < (A.L j).scalar by linarith)),
        (Metric.tendsto_nhds.mp hr' r hr)] with i hi hd _
    exact ⟨le_of_lt hi,by simpa only [Real.dist_eq,Pi.div_apply] using hd⟩
  · exact Eventually.of_forall fun _ hh => False.elim (h hh)

def high (A : Aligned Q D) (i : ℕ) {a : ℝ} (ha : 0 < a)
    (hi : ∀ j, a ≤ (D i).s (A.idx i j) → a ≤ (A.L j).scalar) :
    {k // a ≤ (D i).s k} ↪ A.Active where
  toFun k := ⟨(A.idx i).symm k, (ha.trans_le (hi _ (by simpa only
    [Equiv.apply_symm_apply] using k.property))).ne'⟩
  inj' := fun _ _ h => Subtype.ext ((A.idx i).symm.injective (congrArg Subtype.val h))

end Aligned

end Paper
end AncientKRF
end

import KRFSphere.Levi
import KRFFlat.Energy
import KRFParallel.Coordinates
import DifferentialGeometry.Geometry.Metric.Construction.SmoothMetricFromCoefficients

/-! # The metric of a smooth strictly plurisubharmonic function -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.DifferentialForm (ofCotangent exteriorDerivative exteriorDerivative_ofCotangent_apply)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

namespace AncientKRF.Sphere
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M} {J : TangentJ I M}
local notation "N" => Module.finrank ℝ E

variable [I.Boundaryless] {ρ : M → ℝ}


open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial
open DifferentialGeometry.Geometry.Curvature
open Filter FiberBundle
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

theorem levi_smooth (hk : IsKahler g J) (hρ : ContMDiff I 𝓘(ℝ,ℝ) ∞ ρ)
    (X Y : SmoothField I M) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun y => levi g J ρ y (X y) (Y y)) := by
  have h (A B : SmoothField I M) :
      ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun y => hessFun g ρ y (A y) (B y)) := by
    have d := covApply_contMDiff (leviCivitaConnection g) A.contMDiff
      (gradFun_contMDiff_total g hρ)
    simp only [hessFun_eq_cov_grad g hρ]
    intro y
    exact (contMDiffAt_totalSpace_iff.mp
      (g.contMDiff.contMDiffAt.clm_bundle_apply₂ (d y) (B.contMDiff y))).2
  exact (h X Y).add (h ⟨fun y => J y (X y),hk.smooth X X.contMDiff⟩
    ⟨fun y => J y (Y y),hk.smooth Y Y.contMDiff⟩)

theorem StrictPSH.levi_metric (hρ : StrictPSH g J ρ) (hk : IsKahler g J) :
    ∃ q : SmoothRiemannianMetric I M, ∀ x v w,
      q.inner x v w = levi g J ρ x v w := by
  let gm (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap {
      toFun := fun v => (levi g J ρ x v).toContinuousLinearMap
      map_add' := by intro v w; ext u; simp
      map_smul' := by intro a w; ext u; simp }
  refine smoothMetric_of_localCoeff (I := I) gm ?_ hρ.positive ?_
  · intro x v w
    change levi g J ρ x v w = levi g J ρ x w v
    rw [levi_apply,levi_apply,hessFun_symm_of_boundaryless g hρ.smooth x v w,
      hessFun_symm_of_boundaryless g hρ.smooth x (J x v) (J x w)]
  intro a i j x hx
  have hx' : x ∈ chartLeviCivitaGoodSet (I := I) a := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source, extChartAt_source_eq_chartAt_source]
    rwa [TangentBundle.trivializationAt_baseSet] at hx
  obtain ⟨X,hX⟩ := Flat.localize (Parallel.fixed_smooth hx' (mdlBasis E i))
  obtain ⟨Y,hY⟩ := Flat.localize (Parallel.fixed_smooth hx' (mdlBasis E j))
  apply ContMDiffAt.contMDiffWithinAt
  apply ((levi_smooth hk hρ.smooth X Y) x).congr_of_eventuallyEq
  filter_upwards [hX,hY] with y h₁ h₂
  rw [h₁,h₂]
  rfl

end AncientKRF.Sphere
end

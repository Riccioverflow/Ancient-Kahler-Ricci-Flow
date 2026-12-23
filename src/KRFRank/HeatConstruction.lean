import KRFRank.HeatDensity

/-! # The scalar heat semigroup on probability densities -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Intrinsic
open DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp

namespace AncientKRF.EntropyRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {g : SmoothRiemannianMetric I M} {τ : ℝ}

attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
local notation "Smooth" => ContMDiff I 𝓘(ℝ,ℝ) ∞

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Elliptic.Regularity
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator.Hessian.Trace

variable {u : ℝ → M → ℝ} {t : ℝ}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "D₊" => RealTimeInterval.closedInfinite 0
local notation "dimR" => (Module.finrank ℝ E : ℝ)


open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain

variable [NeZero (Module.finrank ℝ E)] {v : M → ℝ}

def runHeat (g : SmoothRiemannianMetric I M) (hv : Smooth v) : ℝ → M → ℝ :=
  scalarHeatFlow g (smoothToLp g ⟨v,hv⟩)

theorem runHeat_zero (g : SmoothRiemannianMetric I M) (hv : Smooth v) :
    runHeat g hv 0 = v :=
  funext (scalarHeatFlow_smoothInitial_zero_apply g ⟨v,hv⟩)

theorem runHeat_solution (hv : Smooth v) (hp : ∀ x, 0 < v x)
    (hm : (∫ x, v x ∂μg g) = 1) : HeatDensity g (runHeat g hv) where
  joint _ hT := scalarHeatFlow_smoothInitial_contMDiffOn_closed g ⟨v,hv⟩ hT
  slice s hs := scalarHeatFlow_smoothInitial_slice_contMDiff g ⟨v,hv⟩
    (show s ∈ Icc 0 s from ⟨hs,le_rfl⟩)
  pos s hs := scalarHeatFlow_smoothInitial_strict_pos g ⟨v,hv⟩ hs hp s ⟨hs,le_rfl⟩
  mass s hs := (scalarHeatFlow_smoothInitial_mass_invariant g ⟨v,hv⟩
    (show s ∈ Icc 0 s from ⟨hs,le_rfl⟩)).trans hm
  equation s hs x := by
    have Hs := scalarHeatFlow_isHeatOnStationary_smoothInitial g ⟨v,hv⟩
      (show 0 ≤ s+1 by linarith)
    have he := Hs.equation s (show s ∈ Ioo 0 (s+1) from ⟨hs,by linarith⟩) x
    rw [zero_mul,add_zero,laplacianAt_eq_delta _ s
      (Hs.sliceSmooth s ⟨hs.le,by linarith⟩) rfl x] at he
    exact he


end AncientKRF.EntropyRigidity
end

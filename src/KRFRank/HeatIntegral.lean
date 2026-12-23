import KRFRank.HeatDensity
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.FiniteIntegral
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.CompactIntegral

/-! # Differentiation of space integrals at positive times -/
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


open DifferentialGeometry.Analysis.Integration.Measure.Parametric

omit [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem time_slice_differentiable {f : ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ,ℝ).prod I) Iᵣ ∞
      (fun p : ℝ × M => f p.1 p.2) (Ioi 0 ×ˢ univ)) (ht : 0 < t) (x : M) :
    DifferentiableAt ℝ (fun s => f s x) t := by
  have h := (hf (t,x) ⟨ht,mem_univ x⟩).contMDiffAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  exact (contMDiffAt_iff_contDiffAt.mp
    (h.comp t (contMDiffAt_id.prodMk contMDiffAt_const))).differentiableAt (by simp)

omit [I.Boundaryless] in
theorem integral_time (g : SmoothRiemannianMetric I M) (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ,ℝ).prod I) Iᵣ ∞
      (fun p : ℝ × M => f p.1 p.2) (Ioi 0 ×ˢ univ)) (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x, f s x ∂μg g) (∫ x, deriv (fun s => f s x) t ∂μg g) t ∧
    Continuous (fun x => deriv (fun s => f s x) t) := by
  let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  have hd : ContinuousOn (fun p : ℝ × M => deriv (fun s => f s p.2) p.1)
      (Ioi 0 ×ˢ univ) := by
    intro p hp
    exact (timeDeriv_smoothAt (m := ∞) ((hf p hp).contMDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)) (by simp)).continuousAt.continuousWithinAt
  have hc : Continuous (fun x => deriv (fun s => f s x) t) :=
    hd.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨ht,mem_univ x⟩)
  refine ⟨?_,hc⟩
  let : IsFiniteMeasure (μg g) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have ha := hasFDerivAt_integral_compactOn (μg g) isOpen_Ioi f
    (fun s x => L (deriv (fun r => f r x) s)) hf.continuousOn
    (L.continuous.comp_continuousOn hd)
    (fun _ hs x => (time_slice_differentiable hf hs x).hasDerivAt.hasFDerivAt) t ht
  have hi : Integrable (fun x => L (deriv (fun s => f s x) t)) (μg g) :=
    (L.continuous.comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply ha.hasDerivAt.congr_deriv
  calc
    _ = ∫ x, L (deriv (fun s => f s x) t) 1 ∂μg g :=
      (ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) hi).symm
    _ = _ := by simp [L]


end AncientKRF.EntropyRigidity
end

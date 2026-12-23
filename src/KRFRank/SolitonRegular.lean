import KRFRank.SolitonLocalization
import Mathlib.Analysis.Calculus.Deriv.Support

/-! # Continuity at parameter zero away from the critical set of the test -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Intrinsic
open DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp

namespace AncientKRF.Soliton
open EntropyRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {τ : ℝ}

attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
local notation "Smooth" => ContMDiff I 𝓘(ℝ,ℝ) ∞

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


variable {f : C^∞⟮I, M; ℝ⟯}
local notation "dimR" => (Module.finrank ℝ E : ℝ)

open TwoPlanes
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
variable {J : TangentJ I M}

variable {φ : ℝ → ℝ}

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] in
theorem localTerm_off (g : SmoothRiemannianMetric I M) (f : M → ℝ) {x : M}
    (hx : f x ∉ tsupport φ) (ε : ℝ) : localTerm φ ε g f x = 0 := by
  have h' : f x ∉ tsupport (deriv φ) := fun h => hx (tsupport_deriv_subset h)
  simp [localTerm,image_eq_zero_of_notMem_tsupport hx,deriv_of_notMem_tsupport hx,
    deriv_of_notMem_tsupport h']

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem localTerm_regular (hn : hamiltonNormalized g f 1)
    (hφ : ContDiff ℝ ∞ φ) (p : ℝ × M) (hp : 0 ≤ p.1)
    (hx : gradFun g f p.2 = 0 → f p.2 ∉ tsupport φ) :
    ContinuousAt (fun q : ℝ × M => localTerm φ q.1 g f q.2) p := by
  have hf : Continuous (fun q : ℝ × M => f q.2) := f.contMDiff.continuous.comp continuous_snd
  by_cases hs : f p.2 ∈ tsupport φ
  · have hpos : 0 < gradSq g f p.2 := g.pos _ _ (fun h => hx h hs)
    have he := hn p.2
    change metricScalarAt g p.2 + gradSq g f p.2 = 1 * f p.2 at he
    have hu : f p.2 - metricScalarAt g p.2 + p.1 ≠ 0 :=
      ne_of_gt (by linarith only [he,hpos,hp])
    have hr : Continuous (fun q : ℝ × M => metricScalarAt g q.2) :=
      (metricScalar_smooth g).continuous.comp continuous_snd
    have hz : Continuous (fun q : ℝ × M => hessianProduct g q.2) :=
      (continuous_const.sub (continuous_const.mul hr)).add
        ((density_continuous g).comp continuous_snd)
    have hq : ContinuousAt (fun q : ℝ × M => pole q.1 f (metricScalarAt g) q.2) p :=
      ((hf.sub hr).add continuous_fst).continuousAt.inv₀ hu
    have h₁ := (contDiff_infty_iff_deriv.mp hφ).2
    have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
    exact continuousAt_fst.mul ((((h₂.continuous.comp hf).continuousAt.mul hq).sub
      (((h₁.continuous.comp hf).continuousAt.mul
        (continuousAt_const.sub hr.continuousAt)).mul (hq.pow 2))).add
      (((hφ.continuous.comp hf).continuousAt.mul hz.continuousAt).mul (hq.pow 3)))
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hf.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport φ).isOpen_compl.mem_nhds hs)] with q hq
    exact (localTerm_off g f hq q.1).symm

end AncientKRF.Soliton
end

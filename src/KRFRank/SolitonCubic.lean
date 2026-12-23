import KRFRank.SolitonLocalization

/-! # Cubic test for the first moment of a shrinking surface -/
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

variable [CompactSpace M]

def cubic (s : ℝ) : ℝ := (s - 2)^3 / 6

theorem cubic_smooth : ContDiff ℝ ∞ cubic := by unfold cubic; fun_prop

theorem cubic_deriv : deriv cubic = fun s => (s - 2)^2 / 2 := by
  funext s
  unfold cubic
  refine ((((hasDerivAt_id' s).sub_const 2).pow 3).div_const 6).deriv.trans ?_
  ring

theorem cubic_deriv_two : deriv (deriv cubic) = fun s => s - 2 := by
  rw [cubic_deriv]
  funext s
  refine ((((hasDerivAt_id' s).sub_const 2).pow 2).div_const 2).deriv.trans ?_
  ring

theorem cubic_integral (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hk : IsKahler g J) (hd : Module.finrank ℝ E = 4) (hb : ∀ x, BKAt g J x)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ x, localTerm cubic ε g f x ∂μg g) = ∫ x, gradSq g f x ∂μg g := by
  rw [(localization hs hn hk hd hb cubic_smooth hε).2,cubic_deriv_two,← first_moment hs hn,hd]
  norm_num

theorem cubic_positive [ConnectedSpace M]
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hk : IsKahler g J) (hd : Module.finrank ℝ E = 4) (hb : ∀ x, BKAt g J x)
    (hf : ∃ x y, f x ≠ f y) {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ x, localTerm cubic ε g f x ∂μg g := by
  rw [cubic_integral hs hn hk hd hb hε,← first_moment hs hn]
  exact first_moment_pos hs hn hf

end AncientKRF.Soliton
end

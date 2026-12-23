import KRFRank.HeatGreen

/-! # First moment of the Hamilton-normalized soliton potential -/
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
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {g : SmoothRiemannianMetric I M} {τ : ℝ}

attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
local notation "Smooth" => ContMDiff I 𝓘(ℝ,ℝ) ∞

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


variable {f : C^∞⟮I, M; ℝ⟯}
local notation "dimR" => (Module.finrank ℝ E : ℝ)

omit [CompactSpace M] in
theorem centered (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1) (x : M) :
    f x - dimR/2 = gradSq g f x - ΔG g f x := by
  have ht := gradientRicciSoliton_trace hs x
  have he := hn x
  change metricScalarAt g x + gradSq g f x = 1 * f x at he
  linarith only [ht,he]

theorem first_moment (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1) :
    (∫ x, f x - dimR/2 ∂μg g) = ∫ x, gradSq g f x ∂μg g := by
  simp_rw [centered hs hn]
  have hi : Integrable (ΔG g f) (μg g) := delta_int g f.contMDiff
  have hz : (∫ x, ΔG g f x ∂μg g) = 0 := delta_zero g f.contMDiff
  rw [integral_sub (int_of_cont g (gradSq_cont g f.contMDiff)) hi,hz,sub_zero]

theorem constant_of_moment [ConnectedSpace M]
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hm : (∫ x, f x - dimR/2 ∂μg g) ≤ 0) : ∀ x y, f x = f y := by
  let : (μg g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  rw [first_moment hs hn] at hm
  have hc := gradSq_cont g f.contMDiff
  have he := DifferentialGeometry.Analysis.eq_zero_of_integral_eq_zero_of_continuous_nonneg
    (μg g) hc (gradSq_nonneg g f) (int_of_cont g hc)
    (hm.antisymm (integral_nonneg (gradSq_nonneg g f)))
  have hz (x : M) : gradientFun g f x = 0 := by
    by_contra h
    exact (g.pos x _ h).ne' (congrFun he x)
  have hd := f.contMDiff.mdifferentiable (by simp)
  refine fun x y => IsLocallyConstant.apply_eq_of_preconnectedSpace (f := (f : M → ℝ))
    (isLocallyConstant_of_mfderiv_eq_zero hd ?_) x y
  intro p
  apply ContinuousLinearMap.ext
  intro v
  change mvfderiv (I := I) (f : M → ℝ) p v = 0
  rw [← inner_gradientFun,hz,map_zero]
  rfl

theorem first_moment_pos [ConnectedSpace M] (hs : gradientRicciSoliton g f 1)
    (hn : hamiltonNormalized g f 1) (hf : ∃ x y, f x ≠ f y) :
    0 < ∫ x, f x - dimR/2 ∂μg g := by
  obtain ⟨x,y,hxy⟩ := hf
  exact lt_of_not_ge (fun h => hxy (constant_of_moment hs hn h x y))

end AncientKRF.Soliton
end

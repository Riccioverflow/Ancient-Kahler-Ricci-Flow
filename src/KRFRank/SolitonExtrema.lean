import KRFRank.SolitonDistribution
import DifferentialGeometry.Geometry.Operator.HessianExtrema

/-! # Critical values on opposite sides of the Einstein value -/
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

variable [ConnectedSpace M]

theorem crosses_middle (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hf : ∃ x y, f x ≠ f y) :
    (∃ x, f x < dimR/2) ∧ (∃ x, dimR/2 < f x) := by
  let : (μg g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hc := f.contMDiff.continuous
  constructor
  · by_contra! hb
    have hq : Continuous (fun x => Real.exp (-f x) * (f x - dimR/2)) :=
      hc.neg.rexp.mul (hc.sub continuous_const)
    have hp (x : M) : 0 ≤ Real.exp (-f x) * (f x - dimR/2) :=
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hb x))
    have hz := DifferentialGeometry.Analysis.eq_zero_of_integral_eq_zero_of_continuous_nonneg
      (μg g) hq hp (int_of_cont g hq) (weighted_center hs hn)
    have he (x : M) : f x = dimR/2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (congrFun hz x)).resolve_left (Real.exp_pos _).ne')
    obtain ⟨x,y,hxy⟩ := hf
    exact hxy ((he x).trans (he y).symm)
  · by_contra! hb
    exact (first_moment_pos hs hn hf).not_ge
      (integral_nonpos (fun x => sub_nonpos.mpr (hb x)))

theorem extrema (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hf : ∃ x y, f x ≠ f y) :
    ∃ p q : M, (∀ x, f p ≤ f x ∧ f x ≤ f q) ∧
      f p < dimR/2 ∧ dimR/2 < f q ∧
      metricScalarAt g p = f p ∧ metricScalarAt g q = f q ∧
      (∀ v, ricciTensor g p v v ≤ (1/2:ℝ) * g.inner p v v) ∧
      (∀ v, (1/2:ℝ) * g.inner q v v ≤ ricciTensor g q v v) := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := crosses_middle hs hn hf
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty f.contMDiff.continuous.continuousOn
  obtain ⟨q,_,hq⟩ := isCompact_univ.exists_isMaxOn univ_nonempty f.contMDiff.continuous.continuousOn
  have hp' : IsLocalMin (f : M → ℝ) p := Eventually.of_forall fun z => hp (mem_univ z)
  have hq' : IsLocalMax (f : M → ℝ) q := Eventually.of_forall fun z => hq (mem_univ z)
  refine ⟨p,q,fun z => ⟨hp (mem_univ z),hq (mem_univ z)⟩,
    lt_of_le_of_lt (hp (mem_univ x)) hx,lt_of_lt_of_le hy (hq (mem_univ y)),?_,?_,?_,?_⟩
  · have hp₀ : gradFun g f p = 0 :=
      gradientFun_eq_zero_of_isLocalMin g hp' (f.contMDiff.mdifferentiable (by simp) p)
    have h := hn p
    rw [hp₀] at h
    simpa using h
  · have hq₀ : gradFun g f q = 0 :=
      gradientFun_eq_zero_of_isLocalMax g hq' (f.contMDiff.mdifferentiable (by simp) q)
    have h := hn q
    rw [hq₀] at h
    simpa using h
  · intro v
    exact (le_add_of_nonneg_right
      (hessFun_apply_self_nonneg_at_spatial_min g hp' f.contMDiff v)).trans_eq (hs p v v)
  intro v
  exact (hs q v v).symm.trans_le (add_le_of_nonpos_right
    (hessFun_apply_self_nonpos_at_spatial_max g hq' f.contMDiff v))

end AncientKRF.Soliton
end

import KRFRank.AllWeightProjection
import KRFRank.GlobalMinimum

/-! # A semidefinite critical point is a global extremum in any dimension -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Soliton
open Symmetry TwoPlanes DifferentialGeometry.Geometry.Operator
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Rk" => Module.finrank ℝ E
open DifferentialGeometry.Analysis.ODE
variable {σ a : ℝ}

variable [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M]

theorem WeightSign.local_min (hw : WeightSign g p σ) (hk : IsKahler g J)
    (hb : StrictBK g J) (hs : gradientRicciSoliton g f 1) (hn : σ ≠ 0)
    (hp : gradFun g f p = 0) : IsLocalMin (signed σ f : M → ℝ) p := by
  have hc : RiemannianMetricComplete g := by constructor; infer_instance
  obtain ⟨A,hA⟩ := radial_chart hc p
  obtain ⟨P,hP,hk',hh⟩ := hw.projector hk hb hs hn
  filter_upwards [hA.project_min hk hs hp hP hk' hh] with y hy
  change signed σ f p ≤ signed σ f y
  exact le_of_not_gt fun hy' => hy'.ne (congrArg (σ * ·) (hy hy'.le).1)

theorem no_pass_strict (hk : IsKahler g J) (hb : StrictBK g J)
    (hs : gradientRicciSoliton g f 1) (hn : σ ≠ 0) :
    NoPass (signed σ f : M → ℝ) := by
  intro x
  have hc : RiemannianMetricComplete g := by constructor; infer_instance
  obtain ⟨A,hA⟩ := radial_chart hc x
  by_cases hp : gradFun g f x = 0
  · by_cases hw : WeightSign g x σ
    · exact Or.inl (hw.local_min hk hb hs hn hp)
    unfold WeightSign at hw
    push Not at hw
    obtain ⟨v,a,hv,hw,ha⟩ := hw
    obtain ⟨b,_,hu⟩ := unit_scale hv g
    have hw' : Weight g x (b • v) a := by
      rw [Weight,map_smul,hw,smul_comm]
    exact Or.inr (hA.downhill hk hs hp hw' hu ha)
  right
  apply hA.regular
  rw [signed_grad]
  exact smul_ne_zero hn hp

theorem WeightSign.global_min (hw : WeightSign g p σ) (hk : IsKahler g J)
    (hb : StrictBK g J) (hs : gradientRicciSoliton g f 1) (hn : σ ≠ 0)
    (hp : gradFun g f p = 0) (q : M) : σ * f p ≤ σ * f q := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  exact (no_pass_strict hk hb hs hn).global_min (signed σ f).contMDiff.continuous
    (hw.local_min hk hb hs hn hp) q

variable [SigmaCompactSpace M] {u : TangentSpace 𝓘(ℝ,E) p}

theorem ricci_max_potential (hk : IsKahler g J) (hb : StrictBK g J)
    (hs : gradientRicciSoliton g f 1) (hu : g.inner p u u = 1)
    (he : ∀ y : M, ∀ v, g.inner y v v = 1 → ricciTensor g y v v ≤ ricciTensor g p u u)
    (q : M) : f q ≤ f p := by
  have hw : WeightSign g p (-1) := by
    intro v c hv hw
    simpa only [neg_one_mul,neg_nonneg] using max_ricci_weights hk hs hb hu he hv hw
  have hp := soliton_extreme_critical hk hs hb hu (Or.inr he)
  simpa only [neg_one_mul,neg_le_neg_iff] using hw.global_min hk hb hs (by norm_num) hp q

theorem ricci_min_potential (hk : IsKahler g J) (hb : StrictBK g J)
    (hs : gradientRicciSoliton g f 1) (hu : g.inner p u u = 1)
    (he : ∀ y : M, ∀ v, g.inner y v v = 1 → ricciTensor g p u u ≤ ricciTensor g y v v)
    (q : M) : f p ≤ f q := by
  have hw : WeightSign g p 1 := by
    intro v c hv hw
    rw [one_mul]
    exact min_ricci_weights hk hs hb hu he hv hw
  have hp := soliton_extreme_critical hk hs hb hu (Or.inl he)
  simpa only [one_mul] using hw.global_min hk hb hs one_ne_zero hp q

end AncientKRF.Soliton
end

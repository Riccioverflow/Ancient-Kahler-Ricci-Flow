import DifferentialGeometry.Geometry.Comparison.Distance.Eikonal
import DifferentialGeometry.Geometry.Metric.Distance.Differential
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
import Mathlib.Tactic

/-! # Squared distance coordinates separate tangent directions -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Analysis.Calculus

namespace AncientKRF.Identify
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  {g : SmoothRiemannianMetric I M}

def distSq (g : SmoothRiemannianMetric I M) (y x : M) : ℝ :=
  (riemannianEDistOf g x y).toReal ^ 2

omit [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] in
theorem smooth_distances (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ y ∈ U, ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (distSq g y) U := by
  obtain ⟨U,ho,hp,hs⟩ := Comparison.Distance.exists_open_contMDiff_riemannianEDistOf_sq g p
  refine ⟨U,ho,hp,fun y hy => ?_⟩
  have h : ContMDiff I (I.prod I) ∞ (fun x : M => (x,y)) :=
    contMDiff_id.prodMk contMDiff_const
  exact hs.comp h.contMDiffOn (fun x hx => ⟨hx,hy⟩)

private theorem touch {u : ℝ → ℝ} {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hz : u 0 = (a*r)^2) (hle : ∀ t < r, u t ≤ (a * (r-t))^2)
    (hd : HasDerivAt u 0 0) : False := by
  have hm : IsLocalMax (fun t => u t - (a * (r-t))^2) 0 := by
    filter_upwards [gt_mem_nhds hr] with t ht
    change u t - _ ≤ u 0 - _
    rw [hz,sub_zero,sub_self]
    exact sub_nonpos.mpr (hle _ ht)
  have he := hm.hasDerivAt_eq_zero (hd.sub
    ((((hasDerivAt_id' (0:ℝ)).const_sub r).const_mul a).pow 2))
  simp only [sub_zero, Nat.reduceSub,pow_one] at he
  norm_num at he
  simp [ha.ne',hr.ne'] at he

/-- At any point, squared distances to arbitrarily close endpoints detect
each nonzero tangent vector. The endpoints may lie in any prescribed neighborhood. -/
theorem separates (hc : RiemannianMetricComplete g) (p : M) {U : Set M} (hU : U ∈ 𝓝 p)
    (v : TangentSpace I p) (hv : v ≠ 0) :
    ∃ y ∈ U, mfderiv I 𝓘(ℝ,ℝ) (distSq g y) p v ≠ 0 := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := hc.complete
  have hn : Metric.TensorInner.Tangent.IsMetricNorm (I := I) g :=
    fun x w => Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm g x w
  let γ := intrinsicGeodesic g hn p v
  have hγ : γ 0 = p := intrinsicGeodesic_zero g hn p v
  have hv' : (mfderiv 𝓘(ℝ,ℝ) I γ 0 1 : E) = (v : E) := intrinsicGeodesic_mfderiv_zero g hn p v
  have hd : MDifferentiableAt 𝓘(ℝ,ℝ) I γ 0 :=
    ((intrinsicGeodesic_contMDiffOn g hn p v).contMDiffAt univ_mem).mdifferentiableAt one_ne_zero
  let a := Real.sqrt (g.inner p v v)
  have ha : 0 < a := Real.sqrt_pos.mpr (g.pos p v hv)
  obtain ⟨V,ho,hp,hsm⟩ := smooth_distances g p
  have hV := ho.mem_nhds hp
  obtain ⟨ρ,hρ,hρ'⟩ := riemannianEDist_expMapIntrinsic_eq_norm_of_small g hn p
  have he : Tendsto γ (𝓝[>] 0) (𝓝 p) := by
    rw [← hγ]
    exact hd.continuousAt.continuousWithinAt
  have hUV : ∀ᶠ s in 𝓝[>] (0:ℝ), γ s ∈ U ∩ V := he (inter_mem hU hV)
  obtain ⟨r,⟨h1,h2⟩,hr,h3⟩ := (hUV.and
    ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and
      (show ∀ᶠ s : ℝ in 𝓝[>] 0, s < ρ/a from
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos hρ ha))))).exists
  have hr' : 0 < r := hr
  have hh : riemannianEDistOf g p (γ r) = ENNReal.ofReal (a*r) := by
    have he' : Real.sqrt (g.inner p (r • v) (r • v)) = a*r :=
      (sqrt_gInner_smul_self g p hr'.le v).trans (mul_comm r a)
    have hlt : a*r < ρ := (lt_div_iff₀' ha).mp h3
    have h := hρ' (w := r • v) (he'.trans_lt hlt)
    unfold γ
    rw [riemannianEDistOf_eq_riemannianEDist g hn,← intrinsicGeodesic_smul g hn p v r]
    exact h.trans (congrArg ENNReal.ofReal he')
  refine ⟨γ r,h1,fun heq => ?_⟩
  apply touch (u := fun t => distSq g (γ r) (γ t)) ha hr'
  · rw [hγ,distSq,hh,ENNReal.toReal_ofReal (mul_pos ha hr').le]
  · intro t ht
    have h := intrinsicGeodesic_riemannianEDist_le g hn p v ht.le
    unfold distSq
    rw [riemannianEDistOf_eq_riemannianEDist g hn]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
        (ENNReal.toReal_ofReal (mul_pos ha (sub_pos.mpr ht)).le)) 2
  · have h := hasDerivAt_comp_mfderiv_along I (distSq g (γ r)) γ 0
      (by rw [hγ]; exact ((hsm _ h2).contMDiffAt hV).mdifferentiableAt (by decide)) hd
    change HasDerivAt _ (mfderiv I 𝓘(ℝ,ℝ) (distSq g (γ r)) (γ 0)
      (mfderiv 𝓘(ℝ,ℝ) I γ 0 1) : ℝ) 0 at h
    rw [hv',hγ,heq] at h
    exact h

end AncientKRF.Identify
end

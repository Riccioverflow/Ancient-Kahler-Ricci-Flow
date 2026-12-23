import KRFRank.RadialEquation

/-! # First critical point and decrease of the signed transverse Hessian -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open TwoPlanes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}
variable {U V : ∀ s, TangentSpace I (γ s)} {t : ℝ} {A : M ≃ₘ⟮I,I⟯ M}

open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Geodesic.Equation
variable {b : ℝ}

variable {f : C^∞⟮I,M;ℝ⟯}

local notation "D" => velocity (I := I) γ

local notation "Z" => slopeOn g f γ
local notation "W" => bendOn g f γ
variable {σ : ℝ}

theorem radial_return [CompactSpace M]
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (hpos : PositiveSections g)
    (hc : ContMDiff Iᵣ I ∞ γ) (hg : IsGeodesic g γ) (hp : gradFun g f (γ 0) = 0)
    (hD : g.inner (γ 0) (D 0) (D 0) = 1)
    (hr : ∀ t > 0, gradFun g f (γ t) = Z t • D t) (hw : 0 < σ * W 0) :
    ∃ b > 0, gradFun g f (γ b) = 0 ∧ σ * W b < 0 ∧ ∀ t ∈ Ioo 0 b, 0 < σ * Z t := by
  have hn : σ ≠ 0 := left_ne_zero_of_mul hw.ne'
  let F (t : ℝ) := σ * f (γ t)
  let G (x : M) := σ * f x
  have hG : Continuous G := continuous_const.mul f.contMDiff.continuous
  obtain ⟨p,_,hm⟩ := isCompact_univ.exists_isMaxOn (show (univ : Set M).Nonempty from
    ⟨γ 0,mem_univ _⟩) hG.continuousOn
  have h₀ : σ * Z 0 = 0 := by rw [slopeOn,hp,map_zero,zero_apply,mul_zero]
  have hwc : Continuous (fun t => σ * W t) := by
    apply continuous_const.mul
    exact continuous_iff_continuousAt.mpr fun s =>
      (hess_pair_deriv hk hs hc (velocity_stationary hc hg s)).continuousAt
  have hd (s : ℝ) (hs' : 0 < s) (hz : 0 < σ * Z s) :
      deriv (fun t => σ * W t) s < 0 := by
    have hV : ParallelSegment g γ D s := fun t _ => velocity_stationary hc hg t
    have hu := (hV.inner hV hc (right_mem_Icc.mpr hs'.le)).trans hD
    have ho : g.inner (γ s) (J (γ s) (D s)) (D s) = 0 := by
      have h := hk.orthogonal (γ s) (D s) (J (γ s) (D s))
      rw [hk.square,map_neg] at h
      linarith only [h,g.symm (γ s) (D s) (J (γ s) (D s))]
    have hsec := hpos _ _ _ ((hk.orthogonal _ _ _).trans hu) hu ho
    have hzero : paperRm g (γ s) (D s) (D s) (D s) (D s) = 0 := by
      linarith only [(hk.identities (γ s)).skew (D s) (D s) (D s) (D s)]
    have h := (hess_radial_deriv hk hs hc (velocity_stationary hc hg s) (hr s hs')).const_mul σ
    rw [show deriv (fun t => σ * W t) s = _ from h.deriv,hzero,zero_add,← mul_assoc,mul_neg]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hz) hsec
  obtain ⟨b,hb,hz,hb',hu⟩ := return_zero (F := F) (z := fun t => σ * Z t)
    (w := fun t => σ * W t) (B := G p) (fun t => (potential_deriv g f hc t).const_mul σ)
    (fun t _ => hm (mem_univ (γ t))) (fun t => (slope_deriv f hc hg t).const_mul σ) hwc h₀ hw hd
  exact ⟨b,hb,(hr b hb).trans (by rw [(mul_eq_zero.mp hz).resolve_left hn,zero_smul]),hb',hu⟩

theorem transverse_drop (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1)
    (hpos : PositiveSections g) (hc : ContMDiff Iᵣ I ∞ γ) (hg : IsGeodesic g γ)
    (hD : g.inner (γ 0) (D 0) (D 0) = 1)
    (hr : ∀ t > 0, gradFun g f (γ t) = Z t • D t)
    (hb : 0 < b) (hz : ∀ t ∈ Ioo 0 b, 0 < σ * Z t)
    (hU : ParallelSegment g γ U b) (hJ : ParallelSegment g γ (fun s => J (γ s) (U s)) b)
    (h₁ : g.inner (γ 0) (U 0) (U 0) = 1)
    (h₂ : g.inner (γ 0) (D 0) (U 0) = 0)
    (h₃ : g.inner (γ 0) (D 0) (J (γ 0) (U 0)) = 0) :
    σ * hessFun g f (γ b) (U b) (U b) < σ * hessFun g f (γ 0) (U 0) (U 0) := by
  let H (s : ℝ) := σ * hessFun g f (γ s) (U s) (U s)
  have hcont : ContinuousOn H (Icc 0 b) := fun s h =>
    ((hess_pair_deriv hk hs hc (hU s h)).const_mul σ).continuousAt.continuousWithinAt
  have hdec : StrictAntiOn H (Icc 0 b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont
    rw [interior_Icc]
    intro s h
    have hv : ParallelSegment g γ D b := fun t _ => velocity_stationary hc hg t
    have ht := Ioo_subset_Icc_self h
    have hv' := (hv.inner hv hc ht).trans hD
    have hu := (hU.inner hU hc ht).trans h₁
    have h₄ := hpos _ _ _ hu hv' ((g.symm _ _ _).trans ((hv.inner hU hc ht).trans h₂))
    have h₅ := hpos _ _ _ ((hk.orthogonal _ _ _).trans hu) hv'
      ((g.symm _ _ _).trans ((hv.inner hJ hc ht).trans h₃))
    have he := (hess_radial_deriv hk hs hc (hU s ht) (hr s h.1)).const_mul σ
    rw [show deriv H s = _ from he.deriv,← mul_assoc,mul_neg]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (hz s h)) (add_pos h₄ h₅)
  exact hdec (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb

end AncientKRF.Soliton
end

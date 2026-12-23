import KRFRank.ReturnSigns

/-! # Local constancy on the fixed set in the absence of a returning nonzero weight -/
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

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Operator

variable {hk : IsKahler g J} {t : ℝ} {x : M} {r : ℝ}

theorem fixed_locally_constant (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hb : StrictBK g J) (hp : gradFun g f p = 0)
    (hn : ∀ (v : TangentSpace I₁ p) (a : ℝ), g.inner p v v = 1 →
      Weight g p v a → a ≠ 0 → Real.cos (a*t) ≠ 1) :
    ∀ᶠ y in 𝓝 p, action hk f t y = y → f y = f p := by
  obtain ⟨e,he⟩ := linear_chart hc hk hs hp
  have hp' : p ∈ e.target := by rw [← he.center]; exact e.map_source he.origin
  filter_upwards [e.open_target.mem_nhds hp'] with y hy
  obtain ⟨v,hv,rfl⟩ : ∃ v ∈ e.source, e v = y := ⟨_,e.map_target hy,e.right_inv hy⟩
  intro h
  have hfix : spin (E := E) hk f p t v = v :=
    (e.left_inv (he.maps t v hv)).symm.trans
      ((congrArg e.symm ((he.equivariant t v hv).symm.trans h)).trans (e.left_inv hv))
  refine he.value v hv (fun s => ?_)
  obtain ⟨b,a,hb',ha⟩ := weight_basis hk hb p
  have heq : ∑ i, g.inner p (b i) v • (b i : E) = v := orth_coordinates b hb' v
  let L : E →L[ℝ] E := mfderiv I₁ I₁ (action hk f s) p
  change L v = v
  conv_lhs => rw [← heq]
  conv_rhs => rw [← heq]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  by_cases hi : a i = 0
  · have hh : L (b i) = (b i : E) := by
      have hd := (ha i).linearization hk hs hp s
      rw [hi,zero_mul,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero] at hd
      exact hd
    rw [hh]
  have hz := (ha i).orthogonal_return hs hp (v := v) hfix
    (hn _ _ (by simp [hb']) (ha i) hi)
  rw [g.symm p (b i),hz,zero_smul,zero_smul]

theorem returning_at_max (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hb : StrictBK g J)
    (hp : action hk f t p = p)
    (he : (∃ q ∈ fixedComponent (action hk f t) p, f p < f q) ∨
      (∃ q ∈ fixedComponent (action hk f t) p, f q < f p))
    (σ : ℝ) (hσ : σ ≠ 0) :
    ∃ x ∈ fixedComponent (action hk f t) p, gradFun g f x = 0 ∧
      IsMaxOn (fun y => σ * f y) (fixedComponent (action hk f t) p) x ∧
      ∃ (v : TangentSpace I₁ x) (a : ℝ), g.inner x v v = 1 ∧ Weight g x v a ∧ a ≠ 0 ∧
        Real.cos (a*t) = 1 := by
  let C := fixedComponent (action hk f t) p
  let F (y : M) := σ * f y
  have hc' : IsCompact C := fixed_compact (action hk f t).continuous hp
  have hf : Continuous F := continuous_const.mul f.contMDiff.continuous
  obtain ⟨q,hq,hh⟩ := hc'.exists_isMaxOn ⟨p,fixed_mem hp⟩ hf.continuousOn
  by_contra! hn
  have hv (x : M) (hx : x ∈ C) (heq : F x = F q) :
      ∀ᶠ y in 𝓝 x, y ∈ C → F y = F q := by
    have hm : IsMaxOn F C x := fun y hy => (hh hy).trans_eq heq.symm
    have hm' : IsExtrOn (f : M → ℝ) C x := by
      rcases hσ.lt_or_gt with hσ | hσ
      · exact Or.inl (fun y hy => le_of_not_gt fun h => (hm hy).not_gt (mul_lt_mul_of_neg_left h hσ))
      exact Or.inr (fun y hy => le_of_mul_le_mul_left (hm hy) hσ)
    have hx' := fixed_extremum_any hc hs hx hm'
    have hn' := hn x hx hx' hm
    filter_upwards [fixed_locally_constant hc hk hs hb hx' hn'] with y hy hy'
    exact (congrArg (σ * ·) (hy (fixed_apply hy'))).trans heq
  have hpc : IsPreconnected C := isPreconnected_connectedComponentIn
  have hl : ∀ x ∈ C, F x = F q := by
    let S := {z | F z = F q}
    have hs' : IsClosed S := isClosed_eq hf continuous_const
    have he' : C ⊆ interior (S ∪ Cᶜ) ∪ Sᶜ := by
      intro y hy
      by_cases he : F y = F q
      · left
        apply mem_interior_iff_mem_nhds.mpr
        filter_upwards [hv y hy he] with z hz
        exact or_iff_not_imp_right.mpr fun h => hz (not_not.mp h)
      exact Or.inr he
    intro x hx
    by_contra hne
    have hq' : q ∈ interior (S ∪ Cᶜ) :=
      (he' hq).resolve_right (fun h => h (show q ∈ S from rfl))
    obtain ⟨z,hz,hz',hz''⟩ := hpc _ _ isOpen_interior hs'.isOpen_compl he'
      ⟨q,hq,hq'⟩ ⟨x,hx,hne⟩
    exact (interior_subset hz').elim hz'' (fun hh => hh hz)
  have hpq (z) (hz : z ∈ C) : f p = f z :=
    mul_left_cancel₀ hσ ((hl p (fixed_mem hp)).trans (hl z hz).symm)
  rcases he with ⟨z,hz,hz'⟩ | ⟨z,hz,hz'⟩
  · exact hz'.ne (hpq z hz)
  exact hz'.ne' (hpq z hz)

end AncientKRF.Soliton
end

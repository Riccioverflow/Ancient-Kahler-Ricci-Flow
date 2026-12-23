import KRFRank.FixedSecond

/-! # Signs and strict bounds at the endpoints of the fastest fixed component -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open EntropyRigidity TwoPlanes

local notation "Eu" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓡 4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {J : TangentJ (𝓡 4) M}
  {f : C^∞⟮𝓡 4,M;ℝ⟯} {p : M} {a b : ℝ}
  {e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)}

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable [CompactSpace M] [ConnectedSpace M]
variable {hk : IsKahler g J} {t : ℝ} {x : M}
variable {r : ℝ}

omit [ConnectedSpace M] in
theorem WeightFrame.endpoint_sign (hw : WeightFrame g p e a b)
    (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g f 1)
    (hp : gradFun g f p = 0) (hr : 0 < r) (he : speed a b = r) (hd : separated a b)
    (hC : p ∈ fixedComponent (action hk f (2*Real.pi/r)) x) :
    (IsMinOn (f : M → ℝ) (fixedComponent (action hk f (2*Real.pi/r)) x) p →
      b = r ∧ |a| < r) ∧
    (IsMaxOn (f : M → ℝ) (fixedComponent (action hk f (2*Real.pi/r)) x) p →
      a = -r ∧ |b| < r) := by
  have ha : Weight g p (e 0) a := by simpa using hw.eigen 0
  have hb : Weight g p (e 2) b := by simpa using hw.eigen 2
  rcases lt_or_gt_of_ne hd.2.2 with h | h
  · have hb' : |b| = r := (max_eq_right h.le).symm.trans he
    have ht := hb.extreme_sign (by simp [hw.orth]) hc hs hp hr hb' hC
    refine ⟨fun hl => ⟨ht.1 hl,h.trans_eq hb'⟩,fun hu => ?_⟩
    exact (not_le_of_gt h (by linarith only [hw.ordered,ht.2 hu,hb',neg_le_abs a])).elim
  have ha' : |a| = r := (max_eq_left h.le).symm.trans he
  have ht := ha.extreme_sign (by simp [hw.orth]) hc hs hp hr ha' hC
  refine ⟨fun hl => ?_,fun hu => ⟨ht.2 hu,h.trans_eq ha'⟩⟩
  exact (not_le_of_gt h (by linarith only [hw.ordered,ht.1 hl,ha',le_abs_self b])).elim

theorem AtSpeed.endpoints (hp : AtSpeed g f r p) (hc : RiemannianMetricComplete g)
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hb : ∀ x, BKAt g J x) (hf : ∃ x y, f x ≠ f y)
    (hr : 0 < r) (hmax : SpeedBound g f r)
    (hA : (action hk f (2*Real.pi/r) : M → M) ≠ id) :
    let C := fixedComponent (action hk f (2*Real.pi/r)) p
    ∃ (x y : M) (u v : ℝ), x ∈ C ∧ y ∈ C ∧
      IsMinOn (f : M → ℝ) C x ∧ IsMaxOn (f : M → ℝ) C y ∧
      gradFun g f x = 0 ∧ gradFun g f y = 0 ∧
      (∃ e, WeightFrame g x e u r) ∧ (∃ e, WeightFrame g y e (-r) v) ∧
      u ≠ 0 ∧ |u| < r ∧ v ≠ 0 ∧ |v| < r ∧
      f x = 2 - 2*(r+u) ∧ f y = 2 + 2*(r-v) ∧ f x < 2 ∧ 2 < f y := by
  let A := action hk f (2*Real.pi/r)
  have hp' : A p = p := action_fixed hk hp.1 _
  have hcompact := fixed_compact A.continuous hp'
  have hne : (fixedComponent A p).Nonempty := ⟨p,fixed_mem hp'⟩
  obtain ⟨x,hx,hl⟩ := hcompact.exists_isMinOn hne f.contMDiff.continuous.continuousOn
  obtain ⟨y,hy,hu⟩ := hcompact.exists_isMaxOn hne f.contMDiff.continuous.continuousOn
  have hx₀ := fixed_extremum hc hs hx (.inl hl)
  have hy₀ := fixed_extremum hc hs hy (.inr hu)
  obtain ⟨e,u,c,hxw⟩ := weight_frame hk (hb x) finrank_euclideanSpace_fin
  obtain ⟨e',d,v,hyw⟩ := weight_frame hk (hb y) finrank_euclideanSpace_fin
  obtain ⟨h₁,h₂⟩ := (hp.propagate hc hs hb hf hr hmax hA hx hx₀).separated hs hf hA hxw
  obtain ⟨h₃,h₄⟩ := (hp.propagate hc hs hb hf hr hmax hA hy hy₀).separated hs hf hA hyw
  obtain ⟨hc',hu'⟩ := (hxw.endpoint_sign hc hs hx₀ hr h₁ h₂ hx).1 hl
  obtain ⟨hd',hv'⟩ := (hyw.endpoint_sign hc hs hy₀ hr h₃ h₄ hy).2 hu
  subst c
  subst d
  refine ⟨x,y,u,v,hx,hy,hl,hu,hx₀,hy₀,⟨e,hxw⟩,⟨e',hyw⟩,h₂.1,hu',h₄.2.1,hv',?_,?_,?_,?_⟩
  · linarith only [hxw.value hn hx₀]
  · linarith only [hyw.value hn hy₀]
  · linarith only [hxw.value hn hx₀,(abs_lt.mp hu').1]
  · linarith only [hyw.value hn hy₀,(abs_lt.mp hv').2]

end AncientKRF.Soliton
end

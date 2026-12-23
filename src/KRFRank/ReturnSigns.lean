import KRFRank.FullWeightBasis
import KRFRank.FixedDirections
import KRFRank.FixedSecond

/-! # Extremal signs on a fixed component for the action in general dimension -/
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

omit [CompactSpace M] [ConnectedSpace M] [T2Space M] [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
theorem path_extremum_any {γ : ℝ → M} (hc : ContMDiff 𝓘(ℝ,ℝ) I₁ ∞ γ)
    (he : IsLocalExtr ((f : M → ℝ) ∘ γ) 0) :
    g.inner (γ 0) (gradFun g f (γ 0)) (mfderiv 𝓘(ℝ,ℝ) I₁ γ 0 1) = 0 := by
  have h₀ : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ((f : M → ℝ) ∘ γ) 0 = 0 := by
    rw [mfderiv_eq_fderiv,he.fderiv_eq_zero]
    ext
    rfl
  rw [mfderiv_comp 0 (f.contMDiff.mdifferentiable (by simp) _) (hc.mdifferentiable (by simp) _)] at h₀
  have hd : gradientFun g f (γ 0) = gradFun g f (γ 0) := rfl
  rw [← hd,inner_gradientFun]
  exact congrArg (fun L => L 1) h₀

omit [ConnectedSpace M] in
theorem fixed_extremum_any (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g f 1)
    (hx : x ∈ fixedComponent (action hk f t) p)
    (he : IsExtrOn (f : M → ℝ) (fixedComponent (action hk f t) p) x) : gradFun g f x = 0 := by
  have ha := fixed_apply hx
  have h₁ : (mfderiv I₁ I₁ (action hk f t) x (gradFun g f x) : E) = (gradFun g f x : E) := by
    rw [action_grad hk hs]
    exact congrArg (fun y => (gradFun g f y : E)) ha
  obtain ⟨γ,hγ,_,h₀,hv,hfix⟩ := fixed_geodesic hc (action hk f t) (action_isometry hk hs t)
    ha (gradFun g f x) h₁
  have hl := he.comp_of_mapsTo (t := univ) (g := γ)
    (fun r _ => fixed_path hx hγ.continuous h₀ hfix r) h₀
  have hz := path_extremum_any (g := g) hγ (hl.isLocalExtr univ_mem)
  let G (y : M) (v : E) := g.inner y (gradFun g f y) v
  have hd : G (γ 0) (mfderiv 𝓘(ℝ,ℝ) I₁ γ 0 1) = G x (gradFun g f x) := congrArg₂ G h₀ hv
  by_contra hn
  exact (g.pos x _ hn).ne' (hd.symm.trans hz)


omit [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] in
theorem spin_inner_any (hs : gradientRicciSoliton g f 1) (hp : gradFun g f p = 0)
    {v : TangentSpace I₁ p} (hv : spin (E := E) hk f p t v = (v:E)) (u : TangentSpace I₁ p) :
    g.inner p v (spin (E := E) hk f p t u) = g.inner p v u := by
  let H (x : M) (v w : E) := g.inner x v w
  have he : H (action hk f t p) (spin (E := E) hk f p t v) (spin (E := E) hk f p t u) = H p v u :=
    action_isometry hk hs t p v u
  rw [hv,action_fixed hk hp] at he
  exact he

omit [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] in
theorem Weight.orthogonal_return {v u : TangentSpace I₁ p} (hu : Weight g p u a)
    (hs : gradientRicciSoliton g f 1) (hp : gradFun g f p = 0)
    (hv : spin (E := E) hk f p t v = (v:E)) (hn : Real.cos (a*t) ≠ 1) :
    g.inner p v u = 0 := by
  have he (z : TangentSpace I₁ p) (hw : Weight g p z a) :
      Real.cos (a*t) * g.inner p v z + Real.sin (a*t) * g.inner p v (J p z) = g.inner p v z := by
    have ht : (spin (E := E) hk f p t z : TangentSpace I₁ p) =
      Real.cos (a*t) • z + Real.sin (a*t) • J p z := hw.linearization hk hs hp t
    have h := spin_inner_any hs hp hv z
    rw [ht,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
    exact h
  have h := he _ (hu.rotate hk)
  rw [hk.square,map_neg,mul_neg,← sub_eq_add_neg] at h
  exact circle_orthogonal (Real.sin_sq_add_cos_sq _) (he u hu) h hn


omit [ConnectedSpace M] in
theorem Weight.return_second {v : TangentSpace I₁ x} (hv : Weight g x v a) (hu : g.inner x v v = 1)
    (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g f 1)
    (hx : gradFun g f x = 0) (hr : 0 < r) (ha : |a| = r)
    (hC : x ∈ fixedComponent (action hk f (2*Real.pi/r)) p) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ,ℝ) I₁ ∞ γ ∧ γ 0 = x ∧
      (∀ s, γ s ∈ fixedComponent (action hk f (2*Real.pi/r)) p) ∧
      deriv (deriv ((f : M → ℝ) ∘ γ)) 0 = a := by
  let T := 2*Real.pi/r
  have he : (mfderiv I₁ I₁ (action hk f T) x v : E) = (v:E) := by
    obtain ⟨hc',hs'⟩ := angle_at_period hr (c := a) (Or.inr ha)
    unfold T
    rw [hv.linearization hk hs hx,hc',hs',one_smul,zero_smul,add_zero]
  obtain ⟨γ,hγ,hgeo,h₀,h₁,hfix⟩ := fixed_geodesic hc (action hk f T)
    (action_isometry hk hs T) (fixed_apply hC) v he
  refine ⟨γ,hγ,h₀,fixed_path hC hγ.continuous h₀ hfix,?_⟩
  rw [deriv_deriv_comp_eq_hessFun g f.contMDiff ((hγ 0).of_le (by simp)) (hgeo 0)]
  let H (x : M) (z : E) := hessFun g f x z z
  have ht := hs x v v
  rw [← inner_ricciSharp,hv,map_smul,smul_apply,smul_eq_mul,hu] at ht
  refine (congrArg₂ H h₀ h₁).trans ?_
  change hessFun g f x v v = a
  linarith only [ht]

omit [ConnectedSpace M] in
theorem Weight.return_sign {v : TangentSpace I₁ x} (hv : Weight g x v a) (hu : g.inner x v v = 1)
    (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g f 1)
    (hx : gradFun g f x = 0) (hr : 0 < r) (ha : |a| = r)
    (hC : x ∈ fixedComponent (action hk f (2*Real.pi/r)) p) :
    (IsMinOn (f : M → ℝ) (fixedComponent (action hk f (2*Real.pi/r)) p) x → a = r) ∧
    (IsMaxOn (f : M → ℝ) (fixedComponent (action hk f (2*Real.pi/r)) p) x → a = -r) := by
  obtain ⟨γ,hγ,h₀,hmem,hd⟩ := hv.return_second hu hc hs hx hr ha hC
  have hh := second_sign (f.contMDiff.continuous.comp hγ.continuous)
  constructor
  · intro h
    have hl : 0 ≤ a := hd ▸ hh.1 ((h.comp_of_mapsTo (t := univ) (g := γ)
      (fun s _ => hmem s) h₀).isLocalMin univ_mem)
    exact (abs_of_nonneg hl).symm.trans ha
  intro h
  have hl : a ≤ 0 := hd ▸ hh.2 ((h.comp_of_mapsTo (t := univ) (g := γ)
    (fun s _ => hmem s) h₀).isLocalMax univ_mem)
  rw [abs_of_nonpos hl] at ha
  exact neg_eq_iff_eq_neg.mp ha

end AncientKRF.Soliton
end

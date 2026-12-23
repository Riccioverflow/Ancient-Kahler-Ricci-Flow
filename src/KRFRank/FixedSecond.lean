import KRFRank.FastComponent
import DifferentialGeometry.Geometry.Connection.Hessian.Geodesic
import Mathlib.Analysis.Calculus.DerivativeTest

/-! # The signed angular speed is a second derivative along a fixed geodesic -/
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

theorem second_sign {u : ℝ → ℝ} (hu : Continuous u) :
    (IsLocalMin u 0 → 0 ≤ deriv (deriv u) 0) ∧
    (IsLocalMax u 0 → deriv (deriv u) 0 ≤ 0) := by
  have hzero (h : IsLocalMin u 0) (h' : IsLocalMax u 0) : deriv (deriv u) 0 = 0 := by
    have he : u =ᶠ[𝓝 0] fun _ => u 0 := by
      filter_upwards [h,h'] with t hl hh
      exact le_antisymm hh hl
    simpa using he.deriv.deriv_eq
  constructor
  · intro h
    by_contra! hn
    exact hn.ne (hzero h (isLocalMax_of_deriv_deriv_neg hn h.deriv_eq_zero hu.continuousAt))
  intro h
  by_contra! hn
  exact hn.ne' (hzero (isLocalMin_of_deriv_deriv_pos hn h.deriv_eq_zero hu.continuousAt) h)

omit [ConnectedSpace M] in
theorem Weight.fixed_second {v : TangentSpace I₄ x} (hv : Weight g x v a) (hu : g.inner x v v = 1)
    (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g f 1)
    (hx : gradFun g f x = 0) (hr : 0 < r) (ha : |a| = r)
    (hC : x ∈ fixedComponent (action hk f (2*Real.pi/r)) p) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ,ℝ) I₄ ∞ γ ∧ γ 0 = x ∧
      (∀ s, γ s ∈ fixedComponent (action hk f (2*Real.pi/r)) p) ∧
      deriv (deriv ((f : M → ℝ) ∘ γ)) 0 = a := by
  let T := 2*Real.pi/r
  have he : (mfderiv I₄ I₄ (action hk f T) x v : Eu) = (v:Eu) := by
    obtain ⟨hc',hs'⟩ := angle_at_period hr (c := a) (Or.inr ha)
    unfold T
    rw [hv.linearization hk hs hx,hc',hs',one_smul,zero_smul,add_zero]
  have : NeZero (Module.finrank ℝ Eu) := ⟨by simp⟩
  obtain ⟨γ,hγ,hgeo,h₀,h₁,hfix⟩ := fixed_geodesic hc (action hk f T)
    (action_isometry hk hs T) (fixed_apply hC) v he
  refine ⟨γ,hγ,h₀,fixed_path hC hγ.continuous h₀ hfix,?_⟩
  rw [deriv_deriv_comp_eq_hessFun g f.contMDiff ((hγ 0).of_le (by simp)) (hgeo 0)]
  let H (x : M) (z : Eu) := hessFun g f x z z
  have ht := hs x v v
  rw [← inner_ricciSharp,hv,map_smul,smul_apply,smul_eq_mul,hu] at ht
  refine (congrArg₂ H h₀ h₁).trans ?_
  change hessFun g f x v v = a
  linarith only [ht]

omit [ConnectedSpace M] in
theorem Weight.extreme_sign {v : TangentSpace I₄ x} (hv : Weight g x v a) (hu : g.inner x v v = 1)
    (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g f 1)
    (hx : gradFun g f x = 0) (hr : 0 < r) (ha : |a| = r)
    (hC : x ∈ fixedComponent (action hk f (2*Real.pi/r)) p) :
    (IsMinOn (f : M → ℝ) (fixedComponent (action hk f (2*Real.pi/r)) p) x → a = r) ∧
    (IsMaxOn (f : M → ℝ) (fixedComponent (action hk f (2*Real.pi/r)) p) x → a = -r) := by
  obtain ⟨γ,hγ,h₀,hmem,hd⟩ := hv.fixed_second hu hc hs hx hr ha hC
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

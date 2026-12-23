import KRFRank.FixedGeodesic
import KRFRank.InvariantGradient
import KRFRank.CommonSpeed

/-! # Extrema along a component of the fixed set are critical in the ambient manifold -/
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

omit [CompactSpace M] [ConnectedSpace M] [T2Space M] in
theorem path_extremum {γ : ℝ → M} (hc : ContMDiff 𝓘(ℝ,ℝ) I₄ ∞ γ)
    (he : IsLocalExtr ((f : M → ℝ) ∘ γ) 0) :
    g.inner (γ 0) (gradFun g f (γ 0)) (mfderiv 𝓘(ℝ,ℝ) I₄ γ 0 1) = 0 := by
  have h₀ : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ((f : M → ℝ) ∘ γ) 0 = 0 := by
    rw [mfderiv_eq_fderiv,he.fderiv_eq_zero]
    ext
    rfl
  rw [mfderiv_comp 0 (f.contMDiff.mdifferentiable (by simp) _) (hc.mdifferentiable (by simp) _)] at h₀
  have hd : gradientFun g f (γ 0) = gradFun g f (γ 0) := rfl
  rw [← hd,inner_gradientFun]
  exact congrArg (fun L => L 1) h₀

omit [ConnectedSpace M] in
theorem fixed_extremum (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g f 1)
    (hx : x ∈ fixedComponent (action hk f t) p)
    (he : IsExtrOn (f : M → ℝ) (fixedComponent (action hk f t) p) x) : gradFun g f x = 0 := by
  have hne : NeZero (Module.finrank ℝ Eu) := ⟨by simp⟩
  have ha := fixed_apply hx
  have h₁ : (mfderiv I₄ I₄ (action hk f t) x (gradFun g f x) : Eu) = (gradFun g f x : Eu) := by
    rw [action_grad hk hs]
    exact congrArg (fun y => (gradFun g f y : Eu)) ha
  obtain ⟨γ,hγ,_,h₀,hv,hfix⟩ := fixed_geodesic hc (action hk f t) (action_isometry hk hs t)
    ha (gradFun g f x) h₁
  have hl := he.comp_of_mapsTo (t := univ) (g := γ)
    (fun r _ => fixed_path hx hγ.continuous h₀ hfix r) h₀
  have hz := path_extremum (g := g) hγ (hl.isLocalExtr univ_mem)
  let G (y : M) (v : Eu) := g.inner y (gradFun g f y) v
  have hd : G (γ 0) (mfderiv 𝓘(ℝ,ℝ) I₄ γ 0 1) = G x (gradFun g f x) := congrArg₂ G h₀ hv
  by_contra hn
  exact (g.pos x _ hn).ne' (hd.symm.trans hz)

end AncientKRF.Soliton
end

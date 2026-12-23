import KRFRank.EqualSpeeds
import KRFRank.LevelConstraint

/-! # An asymmetric critical point on every nontrivial shrinking surface -/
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

theorem unequal_speeds (hc : RiemannianMetricComplete g)
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x) (hf : ∃ x y, f x ≠ f y) :
    ∃ p, gradFun g f p = 0 ∧ ¬ EqualSpeeds g p := by
  by_contra! hh
  obtain ⟨S,hS⟩ := critical_list hc hk hs hb fun x hx =>
    ((hh x hx).period hs hn hk hf hx).1
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty f.contMDiff.continuous.continuousOn
  have hp' : IsLocalMin (f : M → ℝ) p := Eventually.of_forall fun z => hp (mem_univ z)
  have hp₀ : gradFun g f p = 0 :=
    gradientFun_eq_zero_of_isLocalMin g hp' (f.contMDiff.mdifferentiable (by simp) p)
  obtain ⟨r,hr,hper,hmax,_⟩ := ((hh p hp₀).period hs hn hk hf hp₀).2
  have ht (x : M) (hx : x ∈ S) : f x = 2 - 4*r ∨ f x = 2 ∨ f x = 2 + 4*r := by
    have hz := (hS.1 x hx).1
    obtain ⟨s,hs',hper',hmax',hval⟩ := ((hh x hz).period hs hn hk hf hz).2
    have he : s = r := (hmax s hs' hper').antisymm (hmax' r hr hper)
    rwa [he] at hval
  linarith only [hS.three_levels hs hn hk hb hf ht]

theorem constant_of_equal_speeds (hc : RiemannianMetricComplete g)
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x)
    (he : ∀ p, gradFun g f p = 0 → EqualSpeeds g p) :
    ∀ x y, f x = f y := by
  intro x y
  by_contra hxy
  obtain ⟨p,hp,h⟩ := unequal_speeds hc hs hn hk hb ⟨x,y,hxy⟩
  exact h (he p hp)

theorem different_weights (hc : RiemannianMetricComplete g)
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x) (hf : ∃ x y, f x ≠ f y) :
    ∃ (p : M) (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p)) (a b : ℝ),
      gradFun g f p = 0 ∧ WeightFrame g p e a b ∧ |a| ≠ |b| ∧ f p ≠ 2 := by
  obtain ⟨p,hp,h⟩ := unequal_speeds hc hs hn hk hb hf
  obtain ⟨e,a,b,hw⟩ := weight_frame hk (hb p) finrank_euclideanSpace_fin
  have hd : |a| ≠ |b| := fun he => h ⟨e,a,b,hw,he⟩
  refine ⟨p,e,a,b,hp,hw,hd,fun he => ?_⟩
  have ha : a = -b := by linarith only [he,hw.value hn hp]
  exact hd (by rw [ha,abs_neg])

end AncientKRF.Soliton
end

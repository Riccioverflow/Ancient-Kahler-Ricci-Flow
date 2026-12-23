import KRFRank.ComponentRotation
import KRFRank.FixedDirections

/-! # Reading a transported rotation in a critical weight frame -/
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
theorem Weight.angle_agree {w z : TangentSpace I₄ p} {θ : ℝ} (hz : Weight g p z a)
    (hs : gradientRicciSoliton g f 1) (hp : gradFun g f p = 0)
    (hw : spin (E := Eu) hk f p t w = Real.cos θ • (w:Eu) + Real.sin θ • (J p w : Eu))
    (hne : g.inner p w z ≠ 0) : Real.cos (a*t - θ) = 1 := by
  have he (v : TangentSpace I₄ p) (hv : Weight g p v a) :
      Real.cos (a*t - θ)*g.inner p w v + Real.sin (a*t - θ)*g.inner p w (J p v) =
        g.inner p w v := by
    let H (x : M) (u v : Eu) := g.inner x u v
    have h : H (action hk f t p) (spin (E := Eu) hk f p t w)
        (spin (E := Eu) hk f p t v) = H p w v := action_isometry hk hs t p w v
    have h₁ : (spin (E := Eu) hk f p t v : TangentSpace I₄ p) =
        Real.cos (a*t) • v + Real.sin (a*t) • J p v := hv.linearization hk hs hp t
    have h₂ : (spin (E := Eu) hk f p t w : TangentSpace I₄ p) =
        Real.cos θ • w + Real.sin θ • J p w := hw
    rw [action_fixed hk hp] at h
    change g.inner p (spin (E := Eu) hk f p t w) (spin (E := Eu) hk f p t v) = _ at h
    rw [h₁,h₂] at h
    simp only [H,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hk.orthogonal,
      Harnack.kahler_skew hk p w v] at h
    rw [Real.cos_sub,Real.sin_sub]
    linear_combination h
  have h := he _ (hz.rotate hk)
  rw [hk.square,map_neg,mul_neg,← sub_eq_add_neg] at h
  by_contra hn
  exact hne (circle_orthogonal (Real.sin_sq_add_cos_sq _) (he z hz) h hn)

omit [ConnectedSpace M] in
theorem WeightFrame.angle (h : WeightFrame g p e a b) (hs : gradientRicciSoliton g f 1)
    (hp : gradFun g f p = 0) {θ : ℝ}
    (hw : Rotates g J (action hk f t) p (Real.cos θ) (Real.sin θ)) :
    Real.cos (a*t - θ) = 1 ∨ Real.cos (b*t - θ) = 1 := by
  obtain ⟨w,hu,hw⟩ := hw
  have hn : ∃ i, g.inner p w (e i) ≠ 0 := by
    by_contra! hn
    have he : g.inner p w w = 0 := by
      conv_lhs => arg 2; rw [← e.sum_repr w]
      simp only [map_sum,map_smul,hn,smul_zero,Finset.sum_const_zero]
    exact zero_ne_one (he.symm.trans hu)
  obtain ⟨i,hi⟩ := hn
  have H := (h.eigen i).angle_agree (hk := hk) (t := t) (θ := θ) hs hp hw hi
  split at H
  · exact Or.inl H
  · exact Or.inr H

end AncientKRF.Soliton
end

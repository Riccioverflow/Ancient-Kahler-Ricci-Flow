import KRFRank.FixedExtremum

/-! # A direction fixed by the return map is orthogonal to every slower nonzero weight -/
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

theorem circle_orthogonal {c s u v : ℝ} (hc : s^2 + c^2 = 1)
    (h : c*u + s*v = u) (h' : c*v - s*u = v) (hn : c ≠ 1) : u = 0 := by
  have he : (c-1)*u = 0 := by
    linear_combination -(c-1)/2 * h + (s/2) * h' + (u/2) * hc
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn)

omit [ConnectedSpace M] in
theorem spin_inner (hs : gradientRicciSoliton g f 1) (hp : gradFun g f p = 0)
    {v : TangentSpace I₄ p} (hv : spin (E := Eu) hk f p t v = (v:Eu)) (u : TangentSpace I₄ p) :
    g.inner p v (spin (E := Eu) hk f p t u) = g.inner p v u := by
  let H (x : M) (v w : Eu) := g.inner x v w
  have he : H (action hk f t p) (spin (E := Eu) hk f p t v) (spin (E := Eu) hk f p t u) = H p v u :=
    action_isometry hk hs t p v u
  rw [hv,action_fixed hk hp] at he
  exact he

omit [ConnectedSpace M] in
theorem Weight.orthogonal_fixed {v u : TangentSpace I₄ p} (hu : Weight g p u a)
    (hs : gradientRicciSoliton g f 1) (hp : gradFun g f p = 0)
    (hv : spin (E := Eu) hk f p t v = (v:Eu)) (hn : Real.cos (a*t) ≠ 1) :
    g.inner p v u = 0 := by
  have he (z : TangentSpace I₄ p) (hw : Weight g p z a) :
      Real.cos (a*t) * g.inner p v z + Real.sin (a*t) * g.inner p v (J p z) = g.inner p v z := by
    have ht : (spin (E := Eu) hk f p t z : TangentSpace I₄ p) =
      Real.cos (a*t) • z + Real.sin (a*t) • J p z := hw.linearization hk hs hp t
    have h := spin_inner hs hp hv z
    rw [ht,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
    exact h
  have h := he _ (hu.rotate hk)
  rw [hk.square,map_neg,mul_neg,← sub_eq_add_neg] at h
  exact circle_orthogonal (Real.sin_sq_add_cos_sq _) (he u hu) h hn

omit [ConnectedSpace M] in
theorem WeightFrame.slow_fixed (hw : WeightFrame g p e a b)
    (hs : gradientRicciSoliton g f 1) (hp : gradFun g f p = 0)
    {r : ℝ} (hr : 0 < r) (hslow : speed a b < r)
    {v : TangentSpace I₄ p} (hv : spin (E := Eu) hk f p (2*Real.pi/r) v = (v:Eu)) :
    Weight g p v 0 := by
  apply inner_ext_at g p
  intro w
  have h (i : Fin 4) : g.inner p (ricciSharp g p v) (e i) =
      g.inner p ((1/2 - (0:ℝ)) • v) (e i) := by
    let c := if i.val < 2 then a else b
    have hc : |c| < r := by
      unfold c
      split
      · exact (le_max_left _ _).trans_lt hslow
      exact (le_max_right _ _).trans_lt hslow
    have he : Weight g p (e i) c := hw.eigen i
    rw [inner_ricciSharp,ricciTensor_symm,← inner_ricciSharp,he,
      map_smul,smul_apply,smul_eq_mul,map_smul,smul_apply,smul_eq_mul,g.symm p (e i) v]
    by_cases hz : c = 0
    · rw [hz]
    have hn : Real.cos (c*(2*Real.pi/r)) ≠ 1 :=
      fun h => (not_le_of_gt hc) (Soliton.speed_bound hr hz h)
    rw [he.orthogonal_fixed hs hp hv hn,mul_zero,mul_zero]
  rw [← e.sum_repr w]
  simp only [map_sum,map_smul,h]

end AncientKRF.Soliton
end

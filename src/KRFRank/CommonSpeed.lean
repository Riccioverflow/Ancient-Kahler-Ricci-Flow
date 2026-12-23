import KRFRank.Fastest

/-! # When every critical point returns after a single turn -/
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

def CommonSpeed (g : SmoothRiemannianMetric I₄ M) (f : M → ℝ) (r : ℝ) : Prop :=
  ∀ (x : M) (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x)) (a b : ℝ),
    gradFun g f x = 0 → WeightFrame g x e a b →
      (a = 0 ∨ |a| = r) ∧ (b = 0 ∨ |b| = r)

theorem common_speed (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1) (hb : ∀ x, BKAt g J x)
    (hf : ∃ x y, f x ≠ f y) (he : ¬ HasSeparated g f) :
    ∃ r > (0 : ℝ), (action hk f (2*Real.pi/r) : M → M) = id ∧ CommonSpeed g f r ∧
      ∃ y, gradFun g f y = 0 ∧ hessianProduct g y = 0 := by
  obtain ⟨p,e,a,b,hp,hw,hne,_⟩ := different_weights hc hs hn hk hb hf
  have hr := hw.speed_pos hk hs hf hp
  have ht := (hw.return_iff hk hs hf hp).mpr
    fun h => he ⟨p,e,a,b,hp,hw,h⟩
  refine ⟨speed a b,hr,ht,?_,p,hp,?_⟩
  · intro x e' c d hx hw'
    have h₁ := (hw'.return_iff hk hs hf hx).mpr
      fun h => he ⟨x,e',c,d,hx,hw',h⟩
    have h₂ := hw.speed_bound hk hs hf hp (hw'.speed_pos hk hs hf hx) h₁
    have h₃ := hw'.speed_bounds hk hs hx hr ht
    exact ⟨or_iff_not_imp_left.mpr (fun h =>
      ((le_max_left _ _).trans h₂).antisymm (h₃.1 h)),
      or_iff_not_imp_left.mpr (fun h =>
        ((le_max_right _ _).trans h₂).antisymm (h₃.2 h))⟩
  rw [hessianProduct_eq hw]
  by_cases ha : a = 0
  · rw [ha,mul_zero,zero_mul]
  by_cases hb' : b = 0
  · rw [hb',mul_zero]
  exact (he ⟨p,e,a,b,hp,hw,ha,hb',hne⟩).elim

theorem CommonSpeed.levels {r : ℝ} (hr : 0 < r) (h : CommonSpeed g f r)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hf : ∃ x y, f x ≠ f y) (hb : BKAt g J p) (hp : gradFun g f p = 0) :
    (hessianProduct g p = 0 ∧ |f p - 2| = 2*r) ∨
    (hessianProduct g p = 8*r^2 ∧ |f p - 2| = 4*r) ∨
    (hessianProduct g p = -(8*r^2) ∧ f p = 2) := by
  obtain ⟨e,a,b,hw⟩ := weight_frame hk hb finrank_euclideanSpace_fin
  have hd := hw.nontrivial hk hs hp hf
  have hv := hw.value hn hp
  obtain ⟨ha,hb'⟩ := h p e a b hp hw
  rw [hessianProduct_eq hw,abs_eq (by positivity : 0 ≤ 2*r),
    abs_eq (by positivity : 0 ≤ 4*r)]
  rw [abs_eq hr.le] at ha hb'
  rcases ha with ha | ha | ha <;> rcases hb' with hb' | hb' | hb' <;>
    subst a <;> subst b
  · exact (hd.elim (fun h => h rfl) (fun h => h rfl)).elim
  · left; exact ⟨by ring,.inr (by linarith only [hv])⟩
  · left; exact ⟨by ring,.inl (by linarith only [hv])⟩
  · left; exact ⟨by ring,.inr (by linarith only [hv])⟩
  · right; left; exact ⟨by ring,.inr (by linarith only [hv])⟩
  · right; right; exact ⟨by ring,by linarith only [hv]⟩
  · left; exact ⟨by ring,.inl (by linarith only [hv])⟩
  · right; right; exact ⟨by ring,by linarith only [hv]⟩
  · right; left; exact ⟨by ring,.inl (by linarith only [hv])⟩

end AncientKRF.Soliton
end

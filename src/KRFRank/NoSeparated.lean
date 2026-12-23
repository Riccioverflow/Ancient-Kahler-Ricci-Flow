import KRFRank.SaddleLevel

/-! # Exclusion of separated nonzero weights on positively curved shrinking surfaces -/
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
variable {x y : M} {u v : ℝ}

theorem forced_level {u v t : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : (2-2*(2*u+v)-t)/(8*(u+v)*u) + (2+2*(u+2*v)-t)/(8*(-(u+v))*(-v)) = 0) :
    t = 2 + 2*(u-v) := by
  have hr := add_pos hu hv
  have he : ((2-2*(2*u+v)-t)/(8*(u+v)*u) + (2+2*(u+2*v)-t)/(8*(-(u+v))*(-v))) *
      (8*u*v) = 2 + 2*(u-v) - t := by
    field_simp
    ring
  rw [h,zero_mul] at he
  linarith only [he]

variable [CompactSpace M] [ConnectedSpace M]

theorem no_separated (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hpos : PositiveSections g) (hb : ∀ x, BKAt g J x) (hf : ∃ x y, f x ≠ f y) :
    ¬ HasSeparated g f := by
  classical
  intro hex
  obtain ⟨x,y,u,v,h⟩ := poles_of_separated hc hk hs hn hpos hb hf hex
  obtain ⟨S,hS⟩ := h.list hc hk hs hb
  obtain ⟨t,ht⟩ := h.saddle_value hc hk hs hn hpos hb hS
  have ht' := hS.three_levels hs hn hk hb hf (r := f x) (s := f y) (t := t) (by
    intro p hp
    by_cases hx : p = x
    · exact .inl (congrArg f hx)
    by_cases hy : p = y
    · exact .inr (.inl (congrArg f hy))
    exact .inr (.inr (ht p hp hx hy)))
  let D (p : M) := (f p - t) / hessianProduct g p
  have he : ∑ p ∈ S, D p = 0 := by
    calc
      _ = criticalSum g f S 1 + (2-t) * criticalSum g f S 0 := by
        rw [criticalSum,criticalSum,Finset.mul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by simp only [D,pow_one,pow_zero]; ring
      _ = 0 := by rw [hS.linear_test hs hn hk hb,hS.constant_test hs hn hk hb,mul_zero,add_zero]
  have hd : ∑ p ∈ (S.erase x).erase y, D p = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hy,hp⟩ := Finset.mem_erase.mp hp
    obtain ⟨hx,hp⟩ := Finset.mem_erase.mp hp
    dsimp only [D]
    rw [ht p hp hx hy,sub_self,zero_div]
  rw [sum_two (hS.2 _ h.crit₁) (hS.2 _ h.crit₂) h.distinct D,hd,add_zero] at he
  dsimp only [D] at he
  rw [h.weights₁.product,h.weights₂.product,h.value₁,h.value₂] at he
  linarith only [ht',forced_level h.left h.right he,h.value₁,h.value₂]

theorem positive_common_speed (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hpos : PositiveSections g) (hb : ∀ x, BKAt g J x) (hf : ∃ x y, f x ≠ f y) :
    ∃ r > (0 : ℝ), (action hk f (2*Real.pi/r) : M → M) = id ∧ CommonSpeed g f r ∧
      ∃ y, gradFun g f y = 0 ∧ hessianProduct g y = 0 :=
  common_speed hc hk hs hn hb hf (no_separated hc hk hs hn hpos hb hf)

end AncientKRF.Soliton
end

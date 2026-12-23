import KRFRank.ReturnTime

/-! # A fastest isolated critical point where the return map is nontrivial -/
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

def HasSeparated (g : SmoothRiemannianMetric I₄ M) (f : M → ℝ) : Prop :=
  ∃ (p : M) (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p)) (a b : ℝ),
    gradFun g f p = 0 ∧ WeightFrame g p e a b ∧ separated a b

def SpeedBound (g : SmoothRiemannianMetric I₄ M) (f : M → ℝ) (r : ℝ) : Prop :=
  ∀ (p : M) (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p)) (a b : ℝ),
    gradFun g f p = 0 → WeightFrame g p e a b → speed a b ≤ r

omit [ConnectedSpace M] in
theorem WeightFrame.strict_speed_bound (hw : WeightFrame g p e a b)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1)
    (hp : gradFun g f p = 0) (hd : separated a b) {r : ℝ} (hr : 0 < r)
    (h : (action hk f (2*Real.pi/r) : M → M) = id) : r < speed a b := by
  obtain ⟨ha,hb,hab⟩ := hd
  obtain ⟨hl,hu⟩ := hw.speed_bounds hk hs hp hr h
  rcases lt_or_gt_of_ne hab with he | he
  · exact lt_max_of_lt_right ((hl ha).trans_lt he)
  exact lt_max_of_lt_left ((hu hb).trans_lt he)

theorem fastest (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hb : ∀ x, BKAt g J x)
    (hf : ∃ x y, f x ≠ f y) (hex : HasSeparated g f) :
    ∃ (p : M) (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p)) (a b : ℝ),
      gradFun g f p = 0 ∧ WeightFrame g p e a b ∧ separated a b ∧
      SpeedBound g f (speed a b) ∧ (action hk f (2*Real.pi/speed a b) : M → M) ≠ id := by
  classical
  obtain ⟨y,e,c,d,hy,hw,hd⟩ := hex
  have hF := finite_nondegenerate hc hk hs hb
  have hyn : y ∈ hF.toFinset := hF.mem_toFinset.mpr ⟨hy,by
    rw [hessianProduct_eq hw]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hd.1) hd.2.1⟩
  choose E A B H using fun x => weight_frame hk (hb x) finrank_euclideanSpace_fin
  obtain ⟨p,hp,hmax⟩ := hF.toFinset.exists_max_image (fun x => speed (A x) (B x)) ⟨y,hyn⟩
  have h₀ : gradFun g f p = 0 := (hF.mem_toFinset.mp hp).1
  have hy' : speed c d ≤ speed (A p) (B p) := by
    rw [(hw.unique (H y)).1,(hw.unique (H y)).2]
    exact hmax y hyn
  have hsmall (x : M) (hx : gradFun g f x = 0) (h : ¬ separated (A x) (B x)) :
      speed (A x) (B x) < speed (A p) (B p) :=
    (hw.strict_speed_bound hk hs hy hd ((H x).speed_pos hk hs hf hx)
      (((H x).return_iff hk hs hf hx).mpr h)).trans_le hy'
  have hsep : separated (A p) (B p) :=
    Classical.byContradiction fun h => (lt_irrefl _ (hsmall p h₀ h))
  refine ⟨p,E p,A p,B p,h₀,H p,hsep,?_,
    fun h => ((H p).return_iff hk hs hf h₀).mp h hsep⟩
  intro x e' a b hx hx'
  rw [(hx'.unique (H x)).1,(hx'.unique (H x)).2]
  by_cases h : separated (A x) (B x)
  · apply hmax x
    refine hF.mem_toFinset.mpr ⟨hx,?_⟩
    rw [hessianProduct_eq (H x)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) h.1) h.2.1
  exact (hsmall x hx h).le

end AncientKRF.Soliton
end

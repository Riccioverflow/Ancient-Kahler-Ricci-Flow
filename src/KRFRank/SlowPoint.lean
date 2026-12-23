import KRFRank.FixedDirections

/-! # Near a slower critical point the fixed locus is entirely critical -/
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

def AtSpeed (g : SmoothRiemannianMetric I₄ M) (f : M → ℝ) (r : ℝ) (p : M) : Prop :=
  gradFun g f p = 0 ∧ ∃ (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p)) (a b : ℝ),
    WeightFrame g p e a b ∧ speed a b = r

theorem AtSpeed.isolated (h : AtSpeed g f r p) (hc : RiemannianMetricComplete g)
    (hs : gradientRicciSoliton g f 1) (hf : ∃ x y, f x ≠ f y)
    (hA : (action hk f (2*Real.pi/r) : M → M) ≠ id) : isolated g f p := by
  obtain ⟨hp,e,a,b,hw,rfl⟩ := h
  have hd : separated a b :=
    Classical.byContradiction fun h => hA ((hw.return_iff hk hs hf hp).mpr h)
  have : NeZero (Module.finrank ℝ Eu) := ⟨by simp⟩
  exact ⟨hp,(hw.isolated_iff hc hk hs hp).mpr ⟨hd.1,hd.2.1⟩⟩

theorem slow_neighborhood (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g f 1)
    (hk : IsKahler g J) (hb : BKAt g J p) (hp : gradFun g f p = 0)
    (hr : 0 < r) (hmax : SpeedBound g f r) (h : ¬ AtSpeed g f r p) :
    ∀ᶠ y in 𝓝 p, action hk f (2*Real.pi/r) y = y → gradFun g f y = 0 := by
  have : NeZero (Module.finrank ℝ Eu) := ⟨by simp⟩
  obtain ⟨e,a,b,hw⟩ := weight_frame hk hb finrank_euclideanSpace_fin
  have hslow := lt_of_le_of_ne (hmax p e a b hp hw) (fun he => h ⟨hp,e,a,b,hw,he⟩)
  obtain ⟨D,hD⟩ := linear_chart hc hk hs hp
  have ht : p ∈ D.target := by rw [← hD.center]; exact D.map_source hD.origin
  filter_upwards [D.open_target.mem_nhds ht] with y hy
  obtain ⟨v,hv,rfl⟩ : ∃ v ∈ D.source, D v = y := ⟨_,D.map_target hy,D.right_inv hy⟩
  intro he
  let T := 2*Real.pi/r
  have hiz : spin hk f p T v = v :=
    (D.left_inv (hD.maps T v hv)).symm.trans
      ((congrArg D.symm ((hD.equivariant T v hv).symm.trans he)).trans (D.left_inv hv))
  apply (hD.fixed_iff hv).mpr
  exact (fixed_vector_iff hk hs hp v).mpr (hw.slow_fixed hs hp hr hslow (v := v) hiz)

end AncientKRF.Soliton
end

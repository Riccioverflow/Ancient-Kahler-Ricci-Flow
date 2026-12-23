import KRFRank.FiniteIsolated
import KRFRank.SolitonPair

/-! # Weight products and the finite set of isolated critical points in real dimension four -/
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

theorem isolated_iff_product (hc : RiemannianMetricComplete g)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (hb : BKAt g J p) :
    isolated g f p ↔ gradFun g f p = 0 ∧ hessianProduct g p ≠ 0 := by
  have : NeZero (Module.finrank ℝ Eu) := ⟨by simp⟩
  obtain ⟨e,a,b,hw⟩ := weight_frame hk hb finrank_euclideanSpace_fin
  unfold isolated
  refine and_congr_right fun hp => ?_
  rw [hw.isolated_iff hc hk hs hp,hessianProduct_eq hw]
  simp

theorem finite_nondegenerate (hc : RiemannianMetricComplete g)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (hb : ∀ x, BKAt g J x) :
    {x | gradFun g f x = 0 ∧ hessianProduct g x ≠ 0}.Finite := by
  have : NeZero (Module.finrank ℝ Eu) := ⟨by simp⟩
  exact (isolated_finite hc hk hs).subset
    (fun x hx => (isolated_iff_product hc hk hs (hb x)).mpr hx)

theorem isolated_at_middle (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hf : ∃ x y, f x ≠ f y) (hb : BKAt g J p)
    (hp : gradFun g f p = 0) (he : f p = 2) :
    isolated g f p ∧ hessianProduct g p < 0 := by
  obtain ⟨e,a,b,hw⟩ := weight_frame hk hb finrank_euclideanSpace_fin
  have h₁ := hw.value hn hp
  have h₂ : b = -a := by linarith
  have ha : a ≠ 0 := by
    rcases hw.nontrivial hk hs hp hf with h | h
    · exact h
    rw [h₂,neg_ne_zero] at h
    exact h
  have hz : hessianProduct g p < 0 := by
    rw [hessianProduct_eq hw,h₂]
    nlinarith only [sq_pos_of_ne_zero ha]
  exact ⟨(isolated_iff_product hc hk hs hb).mpr ⟨hp,hz.ne⟩,hz⟩

end AncientKRF.Soliton
end

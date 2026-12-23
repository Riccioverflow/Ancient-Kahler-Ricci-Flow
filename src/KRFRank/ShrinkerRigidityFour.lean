import KRFRank.IsolatedTests
import KRFRank.EndpointTest
import KRFRank.NoSeparated

/-! # Rigidity of compact positively curved Kähler gradient shrinkers in real dimension four -/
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
variable {σ : ℝ}
variable [CompactSpace M] [ConnectedSpace M]
variable {S : Finset M} {r : ℝ}

theorem CriticalData.no_common_speed (h : CriticalData g J f S) (hc : RiemannianMetricComplete g)
    (hf : ∃ x y, f x ≠ f y) (hr : 0 < r) (hm : CommonSpeed g f r)
    (hp : gradFun g f p = 0) (hz : hessianProduct g p = 0) : False := by
  have hd (q : M) (hq : gradFun g f q = 0) (hz' : hessianProduct g q = 0) :
      |f q - 2| = 2*r :=
    (hm.degenerate_iff hr h.kahler h.soliton h.normalized hf (h.bk q) hq).mp hz'
  by_cases he : ∃ x ∈ S, 0 < hessianProduct g x
  · obtain ⟨x,hx,hx'⟩ := he
    have hne : f p - 2 ≠ 0 := abs_pos.mp (by rw [hd p hp hz]; positivity)
    have hv := h.opposite hc hf hr hm hp hz hx hx'
    apply h.endpoint_obstruction hf hne
    · intro q hq hz'
      left
      linarith only [hv,h.opposite hc hf hr hm hq hz' hx hx']
    intro y hy
    rw [h.only_positive hc hf hr hm hp hz hx hx' y hy]
    exact hv
  apply h.endpoint_obstruction hf (d := 2*r) (by positivity)
  · intro q hq hz'
    rcases (abs_eq (by positivity : 0 ≤ 2*r)).mp (hd q hq hz') with hl | hl
    · exact .inl hl
    exact .inr ⟨by positivity,hl⟩
  intro x hx
  have hneg : ∑ q ∈ S, 1 / hessianProduct g q < 0 := by
    apply Finset.sum_neg _ ⟨x,hx⟩
    intro y hy
    have hy' : hessianProduct g y < 0 := lt_of_le_of_ne
      (le_of_not_gt fun h => he ⟨y,hy,h⟩) ((h.mem y).mp hy).2
    exact div_neg_of_pos_of_neg zero_lt_one hy'
  exact (hneg.not_ge h.residue_tests.1).elim

theorem positive_shrinker_constant_four (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hpos : PositiveSections g) (hb : ∀ x, BKAt g J x) :
    ∀ x y, f x = f y := by
  classical
  by_contra! hf
  obtain ⟨r,hr,_,hm,p,hp,hz⟩ := positive_common_speed hc hk hs hn hpos hb hf
  have hi := finite_nondegenerate hc hk hs hb
  have h : CriticalData g J f hi.toFinset :=
    ⟨hs,hn,hk,hb,fun _ => hi.mem_toFinset,fun _ hq hz' =>
      hm.negative_product hr hc hk hs hn hb hpos hf hq hz'⟩
  exact h.no_common_speed hc hf hr hm hp hz

end AncientKRF.Soliton
end

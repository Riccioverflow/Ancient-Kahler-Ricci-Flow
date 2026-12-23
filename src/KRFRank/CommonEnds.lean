import KRFRank.CriticalRegion
import KRFRank.GlobalBounds

/-! # Global position and uniqueness of the isolated extrema at a common speed -/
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
variable {S : Finset M} {x y : M} {r : ℝ}

theorem CriticalData.semidefinite (h : CriticalData g J f S) (hc : RiemannianMetricComplete g)
    (hf : ∃ x y, f x ≠ f y) (hp : gradFun g f p = 0) (hz : 0 ≤ hessianProduct g p) :
    (∀ q, (f p - 2) * (f q - 2) ≤ (f p - 2)^2) ∧
    (0 < hessianProduct g p → ∀ q, f q = f p → q = p) := by
  obtain ⟨e,a,b,he⟩ := weight_frame h.kahler (h.bk p) finrank_euclideanSpace_fin
  have hv := he.value h.normalized hp
  rw [he.pair.product] at hz ⊢
  have hn : a+b ≠ 0 := by
    intro hh
    rcases he.nontrivial h.kahler h.soliton hp hf with ha | hb
    · nlinarith only [hz,sq_pos_of_ne_zero ha,congrArg (a * ·) hh]
    nlinarith only [hz,sq_pos_of_ne_zero hb,congrArg (b * ·) hh]
  constructor
  · intro q
    have hq := he.pair.global_bound hc h.kahler h.soliton h.bk hp hn
      (by nlinarith only [hz,sq_nonneg a]) (by nlinarith only [hz,sq_nonneg b]) q
    rw [hv]
    nlinarith only [hq,congrArg ((a+b) * ·) hv]
  intro hpos q hq
  exact he.pair.unique_bound (σ := a+b) hc h.kahler h.soliton h.bk hp
    (by nlinarith only [hpos,sq_nonneg a]) (by nlinarith only [hpos,sq_nonneg b])
    (by rw [hq])

theorem CriticalData.opposite (h : CriticalData g J f S) (hc : RiemannianMetricComplete g)
    (hf : ∃ x y, f x ≠ f y) (hr : 0 < r) (hm : CommonSpeed g f r)
    (hp : gradFun g f p = 0) (hz : hessianProduct g p = 0)
    (hx : x ∈ S) (hx' : 0 < hessianProduct g x) :
    f x - 2 = -2 * (f p - 2) := by
  have hd := (hm.degenerate_iff hr h.kahler h.soliton h.normalized hf (h.bk p) hp).mp hz
  have he := (h.semidefinite hc hf hp hz.ge).1 x
  rcases hm.levels hr h.kahler h.soliton h.normalized hf (h.bk x)
      ((h.mem x).mp hx).1 with ⟨hu,_⟩|⟨_,hu⟩|⟨hu,_⟩
  · exact (hx'.ne' hu).elim
  · rw [abs_eq (by positivity : 0 ≤ 2*r)] at hd
    rw [abs_eq (by positivity : 0 ≤ 4*r)] at hu
    rcases hd with hd|hd <;> rcases hu with hu|hu <;>
      rw [hu,hd] at he ⊢ <;> first | ring1 | nlinarith only [he,sq_pos_of_pos hr]
  nlinarith only [hx',hu,sq_nonneg r]

theorem CriticalData.unique_positive (h : CriticalData g J f S) (hc : RiemannianMetricComplete g)
    (hf : ∃ x y, f x ≠ f y) (hr : 0 < r) (hm : CommonSpeed g f r)
    (hp : gradFun g f p = 0) (hz : hessianProduct g p = 0)
    (hx : x ∈ S) (hx' : 0 < hessianProduct g x)
    (hy : y ∈ S) (hy' : 0 < hessianProduct g y) : y = x := by
  apply (h.semidefinite hc hf ((h.mem x).mp hx).1 hx'.le).2 hx'
  linarith only [h.opposite hc hf hr hm hp hz hx hx',h.opposite hc hf hr hm hp hz hy hy']

end AncientKRF.Soliton
end

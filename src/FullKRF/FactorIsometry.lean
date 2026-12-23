import FullKRF.FactorOffset
import FullKRF.CompactPairs

/-! # Rigidity of compact factors from comparisons on increasing strips -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u v
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false


namespace RealFactor
variable {k m j l : ℕ} (A : RealFactor.{u} k) (B : RealFactor.{v} j)

theorem d_comm (x y : A.X) : A.d x y = A.d y x := by
  unfold d
  rw [riemannianEDistOf_comm]

theorem StripPair.cross {A : RealFactor.{u} k} {B : RealFactor.{v} j}
    {a : A.total m} {b : B.total l} {R L δ : ℝ}
    (U : StripPair A B a b R L)
    (hL : L ≤ 1+δ) (hδ : 0 < δ) (hr : δ < R)
    (hg : ∀ y : B.X, dist (U.g (y,b.2)).2 a.2 ≤ δ)
    (x : A.X) (y : B.X) :
    B.d (U.f (x,a.2)).1 y ≤ (1+δ) * (A.d x (U.g (y,b.2)).1 + δ) := by
  have h : 0 < R := hδ.trans hr
  have hu := U.forward (x,a.2) (U.g (y,b.2)) (by simpa using h) ((hg y).trans_lt hr)
  rw [U.right (y,b.2) (by simpa using h)] at hu
  refine ((B.fst_le _ _).trans hu).trans ?_
  apply mul_le_mul hL _ (A.D_nonneg _ _) (by positivity)
  refine (A.D_le_add _ _).trans (add_le_add le_rfl ?_)
  rw [dist_comm]
  exact hg y

/-- An isometry of the compact Riemannian distance spaces. -/
def Isometric : Prop :=
  ∃ e : A.X ≃ B.X, ∀ x y, riemannianEDistOf B.g (e x) (e y) = riemannianEDistOf A.g x y

def HasStrips (m l : ℕ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η →
    ∃ (a : A.total m) (b : B.total l) (L : ℝ),
      0 ≤ L ∧ L ≤ 1+η ∧ Nonempty (StripPair A B a b R L)

theorem isometric_of_strips (h : A.HasStrips B m l) : A.Isometric B := by
  let := inducedMetricSpace A.g
  let := inducedMetricSpace B.g
  suffices ∃ e : A.X ≃ B.X, ∀ x y, dist (e x) (e y) = dist x y by
    obtain ⟨e,he⟩ := this
    refine ⟨e,fun x y => ?_⟩
    change edist (e x) (e y) = edist x y
    rw [edist_dist,edist_dist,he]
  apply compact_isometry_of_pairs
  intro δ hδ
  let W := max (Real.sqrt (2*((k:ℝ)-1)) * Real.pi) (Real.sqrt (2*((j:ℝ)-1)) * Real.pi)
  have hw : 0 ≤ W := by unfold W; positivity
  have ha (x y : A.X) : A.d x y ≤ W := (A.d_bounded _ _).trans (le_max_left _ _)
  have hb (x y : B.X) : B.d x y ≤ W := (B.d_bounded _ _).trans (le_max_right _ _)
  let t := 4*W^2 / δ^2 + 1
  have ht : 0 < t := by unfold t; positivity
  have hs : 4*W^2 ≤ (t+1)*δ^2 := by
    unfold t
    rw [add_mul,add_mul,div_mul_cancel₀ _ (by positivity : δ^2 ≠ 0)]
    nlinarith
  let R := 4*t*W + δ + 1
  have hr : 4*t*W < R := by unfold R; linarith
  have hd : δ < R := by unfold R; linarith [show 0 ≤ 4*t*W by positivity]
  have htend : Tendsto (fun e : ℝ => (1+e)^4*t) (𝓝[>] 0) (𝓝 t) := by
    have hc : Continuous (fun e : ℝ => (1+e)^4*t) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hev := htend.eventually (gt_mem_nhds (by linarith : t < t+1))
  obtain ⟨η,hη,hη'⟩ := (hev.and (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  have hηp : 0 < η := hη'
  obtain ⟨a,b,L,hl,h₀,⟨U⟩⟩ := h R (hδ.trans hd) (min η (min δ 1)) (by positivity)
  have hL : L ≤ 1+δ := h₀.trans (by gcongr; exact (min_le_right _ _).trans (min_le_left _ _))
  have hl' : L ≤ 2 := by
    linarith [(min_le_right η (min δ 1)).trans (min_le_right _ _)]
  have hu : L^4*t ≤ t+1 := by
    apply le_trans _ (le_of_lt hη)
    have : L ≤ 1+η := h₀.trans (by gcongr; exact min_le_left _ _)
    gcongr
  have hf := U.offset ht hδ hw ha hl hl' hu hs hr
  have hg := U.rev.offset ht hδ hw hb hl hl' hu hs hr
  refine ⟨fun x => (U.f (x,a.2)).1,fun y => (U.g (y,b.2)).1,fun x y =>
    ⟨U.cross hL hδ hd hg x y,?_⟩⟩
  change A.d x (U.g (y,b.2)).1 ≤ (1+δ)*(B.d (U.f (x,a.2)).1 y + δ)
  rw [A.d_comm,B.d_comm]
  exact U.rev.cross hL hδ hd hf y x

end RealFactor

end Paper
end AncientKRF
end

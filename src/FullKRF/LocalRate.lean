import FullKRF.GrowthCylinder
import FullKRF.LocalZoom
import FullKRF.PeakDistance

/-! # Type I estimate while the terminal core stays close -/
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
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Metric.Family
variable {S : SolutionFamily (I := 𝓡 n) (M := M)} {i m : ℕ} {Q C ε : ℝ}
variable {D a r : ℝ} {p x y : M}


namespace UnitFlow
variable [ConnectedSpace M]
variable (h : UnitFlow S J p D κ)
include h

theorem cylinder (hn : 2 ≤ n) (ha : -D ≤ a) (hh : Retains S p a)
    (hb : b ∈ Icc a 0) (hy : capDist S p b y ≤ 1/4)
    (hlarge : 64 * margin n i ^ 2 < (b-a)*S.scalar b y) :
    Nonempty (GrowthCylinder.{u} n (κ / 8^n) i) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨t,x,Q,L,P,hbig⟩ := h.pick_local ha hb hy _ hlarge
  have hq := P.pos
  have hp := P.gap
  have hc := P.center
  have hn₀ := cap_nonneg S p t x
  have hl : L ≤ 1 := by linarith
  have ht : t-a ≤ 1 := by linarith [P.right,h.short]
  obtain ⟨hu,hr,_,_⟩ := peak_scale hn hq hp hl ht hbig
  have hk := P.left
  let Z := parabolicSolution S t Q hq
  have hz : LocalKahler Z J ((i:ℝ)+2) :=
    h.toLocalKahler.zoom hq P.right (by positivity) (by linarith)
  have hsub : Icc (-(i:ℝ)) 0 ⊆ Icc (-((i:ℝ)+2)) 0 :=
    fun s hs => ⟨by linarith [hs.1],hs.2⟩
  have hs₀ (s : ℝ) (hs : s ∈ Icc (-(i:ℝ)) 0) :
      t+s/Q ∈ Icc (t-((i:ℝ)+2)/Q) t := by
    have hw := div_le_div_of_nonneg_right (hsub hs).1 hq.le
    rw [neg_div] at hw
    exact ⟨by linarith,add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs.2 hq.le)⟩
  have hnear (s : ℝ) (hs : s ∈ Icc (-(i:ℝ)) 0) (z : M)
      (hz : z ∈ riemannianClosedBallOf (Z.metric 0) x i) :
      capDist S p (t+s/Q) z ≤ 3/8-L/2 := by
    unfold Z at hz
    rw [zoom_closed] at hz
    exact h.peak_distance hn ha P hbig (hs₀ s hs) hz
  refine ⟨{ X := M, S := Z, J := J, p := x
            solves := fun _ hs hs' => hz.restrict_start hs hs'
            kahler := fun s hs => hz.kahler s (hsub hs)
            bk := fun s hs => hz.bk s (hsub hs)
            compact := ?_, unit := ?_, upper := ?_, growth := ?_ }⟩
  · unfold Z
    rw [zoom_closed]
    exact h.subcompact ⟨ha.trans hk.le,P.right⟩ (by linarith) (by positivity) (by linarith)
  · unfold Z
    rw [parabolicSolution_scalar]
    change Q⁻¹ * S.scalar (t+0/Q) x = 1
    rw [zero_div,add_zero,P.height,inv_mul_cancel₀ hq.ne']
  · intro s hs z hx
    unfold Z
    rw [parabolicSolution_scalar]
    change Q⁻¹ * S.scalar (t+s/Q) z ≤ 8
    rw [← div_eq_inv_mul,div_le_iff₀ hq]
    exact P.upper _ ⟨hu.trans (hs₀ s hs).1,(hs₀ s hs).2⟩ z (hnear s hs z hx)
  · intro s hs z hx r hpr hri
    have ht₀ := hs₀ s hs
    have hκ := h.positive
    apply zoom_volume (S.metric (t+s/Q)) hq (by positivity) hpr
    exact h.growth ha hh ⟨by linarith [ht₀.1],ht₀.2.trans P.right⟩
      ((hnear s hs z hx).trans_lt (by linarith)) (by positivity)
      ((div_le_div_of_nonneg_right hri (Real.sqrt_nonneg Q)).trans (by linarith))

/-- As long as the terminal core is retained, the Type I constant is
independent of the slab, the manifold and its curvature. -/
theorem typeI (hn : 2 ≤ n) (hi : IsEmpty (GrowthCylinder.{u} n (κ / 8^n) i))
    (ha : -D ≤ a) (hh : Retains S p a)
    (hb : b ∈ Icc a 0) (hy : capDist S p b y ≤ 1/4) :
    (b-a)*S.scalar b y ≤ 64 * margin n i ^ 2 := by
  by_contra! hlarge
  exact hi.false (h.cylinder hn ha hh hb hy hlarge).some

end UnitFlow

end Paper
end AncientKRF
end

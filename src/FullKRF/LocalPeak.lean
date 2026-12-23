import FullKRF.LocalCore

/-! # Choosing a high spacetime maximum on the compact terminal ball -/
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


/-- A spacetime maximum with an explicit time margin and spatial margin. -/
structure LocalPeak (S : SolutionFamily (I := 𝓡 n) (M := M)) (p x : M)
    (a t Q L : ℝ) : Prop where
  left : a < t
  right : t ≤ 0
  height : S.scalar t x = Q
  pos : 0 < Q
  gap : 0 < L
  center : capDist S p t x = 3/8-L
  upper : ∀ s ∈ Icc ((a+t)/2) t, ∀ y, capDist S p s y ≤ 3/8-L/2 →
    S.scalar s y ≤ 8*Q

namespace UnitFlow
variable (h : UnitFlow S J p D κ)
include h

theorem terminal_mem (ht : t ∈ Icc (-D) 0) (hx : capDist S p t x < 1/2) :
    x ∈ riemannianClosedBallOf (S.metric 0) p 1 := by
  apply (h.antitone p x ht h.zero ht.2).trans
  change riemannianEDistOf (S.metric t) p x ≤ ENNReal.ofReal 1
  rw [cap_edist hx]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem pick_local (ha : -D ≤ a) (hb : b ∈ Icc a 0) (hy : capDist S p b y ≤ 1/4)
    (A : ℝ) (hlarge : 64*A^2 < (b-a)*S.scalar b y) :
    ∃ (t : ℝ) (x : M) (Q L : ℝ), LocalPeak S p x a t Q L ∧ A^2 < (t-a)*Q*L^2 := by
  let K := Icc a 0 ×ˢ riemannianClosedBallOf (S.metric 0) p 1
  let W := fun z : ℝ × M =>
    (z.1-a)*S.scalar z.1 z.2 * (max (3/8-capDist S p z.1 z.2) 0)^2
  have hK : IsCompact K := isCompact_Icc.prod h.compactOne
  have hsub : K ⊆ Icc (-D) 0 ×ˢ (univ : Set M) :=
    fun _ hz => ⟨⟨ha.trans hz.1.1,hz.1.2⟩,trivial⟩
  have hsc : ContinuousOn (fun z : ℝ × M => S.scalar z.1 z.2) K :=
    h.solves.scalarCont.mono hsub
  have hcap := (h.toLocalKahler.continuous h.compactOne).mono hsub
  have hw : ContinuousOn W K :=
    ((continuousOn_fst.sub continuousOn_const).mul hsc).mul
      (((continuousOn_const.sub hcap).sup continuousOn_const).pow 2)
  have hyK : (b,y) ∈ K :=
    ⟨hb,h.terminal_mem ⟨ha.trans hb.1,hb.2⟩ (by linarith)⟩
  obtain ⟨⟨t,x⟩,⟨ht,_⟩,hmax⟩ := hK.exists_isMaxOn ⟨(b,y),hyK⟩ hw
  have hbig : A^2 < W (t,x) := by
    refine lt_of_lt_of_le ?_ (hmax hyK)
    have hm : 1/8 ≤ max (3/8-capDist S p b y) 0 := le_max_of_le_left (by linarith)
    calc
      _ < (b-a)*S.scalar b y * (1/8)^2 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hm 2)
        (by nlinarith [sq_nonneg A])
  let Q := S.scalar t x
  let L := 3/8-capDist S p t x
  change A^2 < (t-a)*Q*(max L 0)^2 at hbig
  have hl : 0 < L := by
    by_contra! he
    rw [max_eq_right he] at hbig
    nlinarith [sq_nonneg A]
  rw [max_eq_left hl.le] at hbig
  have hta : a < t := by
    have htt : a ≤ t := ht.1
    exact htt.lt_of_ne (fun he => by rw [he,sub_self] at hbig; nlinarith [sq_nonneg A])
  have hQ : 0 < Q := by
    by_contra! he
    exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hta.le) he)
      (sq_nonneg L)).not_gt ((sq_nonneg A).trans_lt hbig)
  refine ⟨t,x,Q,L,⟨hta,ht.2,rfl,hQ,hl,by unfold L; ring,?_⟩,hbig⟩
  intro s hs z hz
  have hsa : (t-a)/2 ≤ s-a := by linarith [hs.1]
  have hsk : (s,z) ∈ K :=
    ⟨⟨by linarith,hs.2.trans ht.2⟩,
      h.terminal_mem ⟨by linarith,hs.2.trans ht.2⟩ (by linarith)⟩
  have hsup := hmax hsk
  let U := max (3/8-capDist S p s z) 0
  have hU : L/2 ≤ U := le_max_of_le_left (by linarith)
  change (s-a)*S.scalar s z*U^2 ≤ (t-a)*Q*(max L 0)^2 at hsup
  rw [max_eq_left hl.le] at hsup
  have hU' : 0 < U := (half_pos hl).trans_le hU
  have hs' : 0 < s-a := (half_pos (sub_pos.mpr hta)).trans_le hsa
  apply le_of_mul_le_mul_left _ hs'
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hU')
  refine hsup.trans ?_
  calc
    _ = (t-a)/2*(8*Q)*(L/2)^2 := by ring
    _ ≤ _ := by gcongr

end UnitFlow

end Paper
end AncientKRF
end

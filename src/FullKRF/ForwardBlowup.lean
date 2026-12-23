import FullKRF.ForwardRescale
import FullKRF.ForwardExclusion
import FullKRF.ForwardPinch

/-! # Curvature must blow up at the maximal forward time in every dimension -/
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
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.RicciFlow

namespace Forward

variable [CompactSpace M] {T : ℝ}

open Isotropic.Deform
variable [SimplyConnectedSpace M] [NeZero n] (P : FlowTo (F.S.metric (-1)) T)

theorem diameter (h : RealKappa F κ) (hi : StrictPIC2 (F.S.metric (-1))) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Ico 0 T, ∀ Q : ℝ, ∀ hQ : 0 < Q, Q ≤ 2 →
      ∀ x y : M, y ∈ riemannianClosedBallOf (scaleMetric Q hQ (P.S.metric t)) x R := by
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  obtain ⟨d,hd⟩ := exists_riemannianEDistOf_le_of_compact (P.S.metric 0)
  let r := max d 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨2*r,by positivity,?_⟩
  intro t ht Q hQ hQ' x y
  have hm := riemannianEDistOf_antitone_of_ricci_nonnegative P.S P.isSolution
    (a := 0) (b := t) (fun _ hu => ⟨hu.1,hu.2.trans_lt ht.2⟩)
    (fun _ hu => ⟨hu.1,hu.2.trans ht.2⟩) (by
      intro u hu z v
      rw [← metricRicciAt_apply_eq_ricciTensor]
      exact ((strict_forward P h hi ⟨hu.1.le,hu.2.trans ht.2⟩).weak z).ricci z v) x y
    ⟨le_rfl,ht.1⟩ ⟨ht.1,le_rfl⟩ ht.1
  have hh := hm.trans ((hd x y).trans (ENNReal.ofReal_le_ofReal (le_max_left d 1)))
  change riemannianEDistOf _ x y ≤ ENNReal.ofReal _
  rw [edistOf_scale,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul (ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)) hh
    (by positivity) (by positivity)

theorem blowup (h : RealKappa F κ) (hi : StrictPIC2 (F.S.metric (-1)))
    (hm : isMaximalAtTerminalTime P.S 0 T) (C : ℝ) :
    ∃ t ∈ Ico 0 T, ∃ x, C < rmNorm (P.S.metric t) x := by
  by_contra! hu
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : T2Space (TangentBundle (𝓡 n) M) := inferInstance
  have hT := maximal_le P hm (startSegment F)
  let Q := fun i : ℕ => 1 + 1/((i:ℝ)+1)
  have hq (i) : 0 < Q i := by unfold Q; positivity
  have hq' (i) : 1 < Q i := by unfold Q; exact lt_add_of_pos_right _ (by positivity)
  have hl : Tendsto Q atTop (𝓝 1) := by
    simpa [Q] using (tendsto_const_nhds (x := (1:ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hq₂ (i) : Q i ≤ 2 := by
    have h₁ := div_le_self zero_le_one (by simp : (1:ℝ) ≤ (i:ℝ)+1)
    unfold Q
    linarith
  let τ := fun i => T / Q i
  have ht (i) : τ i ∈ Ico (1/2) T :=
    ⟨(le_div_iff₀ (hq i)).mpr (by linarith [hq₂ i]),(div_lt_iff₀ (hq i)).mpr
      (by nlinarith [hq' i,P.time_pos])⟩
  obtain ⟨K,hK,hb⟩ := h.bounded
  let L := max C K + 1
  have hL : 0 < L := by unfold L; linarith [le_max_right C K]
  have hbound (i) (u : ℝ) (h₁ : u ≤ τ i) (x : M) :
      rmNorm ((joined P).metric u) x ≤ Q i * L := by
    refine le_trans (b := L) ?_ (le_mul_of_one_le_left hL.le (hq' i).le)
    have h₂ := h₁.trans_lt (ht i).2
    rcases le_or_gt 0 u with hr|hr
    · rw [joined_right P hr]
      exact (hu u ⟨hr,h₂⟩ x).trans ((le_max_left C K).trans (lt_add_one _).le)
    rw [joined_left P h₂ (hr.trans zero_lt_one)]
    exact (hb _ (by linarith) x).trans ((le_max_right C K).trans (lt_add_one _).le)
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨B,_,he⟩ := samples P hL (fun _ => p) ht hq (fun i => (hq' i).le) hbound
  obtain ⟨c⟩ := B.extract
  obtain ⟨R,hR,hd⟩ := diameter P h hi
  have ht' (i) : τ i ∈ Ico 0 T := ⟨le_trans (by norm_num) (ht i).1,(ht i).2⟩
  have hc := c.compact_of_diameter hR (by
    intro i x
    rw [he,zero_div,add_zero,joined_right P (ht' i).1]
    exact hd _ (ht' i) _ (hq i) (hq₂ i) _ x)
  apply c.no_extension P hm hc hq (fun i => (hq' i).le) hl
  intro i
  rw [he,neg_div,show τ i + -(T/Q i) = 0 from add_neg_cancel _,joined_right P le_rfl,P.start]

end Forward

end Paper
end AncientKRF
end

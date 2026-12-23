import FullKRF.ForwardBlowup
import FullKRF.RealPinch

/-! # Successive spacetime maxima of scalar curvature and pointed rescalings -/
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

open Isotropic Isotropic.Deform Isotropic.Pinching
variable [SimplyConnectedSpace M] [NeZero n] (P : FlowTo (F.S.metric (-1)) T)

local notation "Iₙ" => (𝓡 n)
local notation "Idn" => Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
local notation "gₜ" => P.S.metric t
open Factor

theorem scalar_max (ht : t ∈ Ico 0 T) :
    ∃ b ∈ Icc 0 t, ∃ x : M, ∀ u ∈ Icc 0 t, ∀ y,
      metricScalarAt (P.S.metric u) y ≤ metricScalarAt (P.S.metric b) x := by
  obtain ⟨q,hq,hq'⟩ := exists_between ht.2
  let H := slice P hq'
  let K := Icc (0-q) (t-q) ×ˢ (univ : Set M)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hc : ContinuousOn (fun z : ℝ × M => H.S.scalar z.1 z.2) K :=
    H.onPast.scalarCont.mono (fun z hz => ⟨hz.1.2.trans (sub_nonpos.mpr hq.le),mem_univ _⟩)
  have he : K.Nonempty := (nonempty_Icc.mpr (sub_le_sub ht.1 le_rfl)).prod univ_nonempty
  obtain ⟨⟨b,x⟩,⟨hb,_⟩,hm⟩ := hk.exists_isMaxOn he hc
  change b ∈ Icc (0-q) (t-q) at hb
  have h₀ : 0 ≤ q+b := by linarith [hb.1]
  refine ⟨q+b,⟨h₀,by linarith [hb.2]⟩,x,?_⟩
  intro u hu y
  have hh := hm (show (u-q,y) ∈ K from
    ⟨⟨sub_le_sub hu.1 le_rfl,sub_le_sub hu.2 le_rfl⟩,mem_univ y⟩)
  change metricScalarAt (H.S.metric (u-q)) y ≤ metricScalarAt (H.S.metric b) x at hh
  rw [show H.S.metric (u-q) = P.S.metric u from slice_metric P hq' hu.1,
    show H.S.metric b = P.S.metric (q+b) from joined_right P h₀] at hh
  exact hh

theorem scalar_records (h : RealKappa F κ) (hi : StrictPIC2 (F.S.metric (-1)))
    (hm : isMaximalAtTerminalTime P.S 0 T) (C : ℝ) :
    ∃ t ∈ Ico (1/2) T, ∃ x : M, C < metricScalarAt (P.S.metric t) x ∧
      ∀ u ∈ Icc 0 t, ∀ y, metricScalarAt (P.S.metric u) y ≤ metricScalarAt (P.S.metric t) x := by
  obtain ⟨K,_,hk⟩ := h.bounded
  let A := max C ((n:ℝ)^2 * K)
  obtain ⟨t,ht,x,hx⟩ := blowup P h hi hm ((n:ℝ)^2 * (18 * A))
  have ha : A < metricScalarAt (P.S.metric t) x := by
    have hh := hx.trans_le (((strict_forward P h hi ht).weak x).norm_le x)
    exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left hh (sq_nonneg _)) (by norm_num)
  obtain ⟨b,hb,y,hy⟩ := scalar_max P ht
  have hl := ha.trans_le (hy _ (right_mem_Icc.mpr ht.1) x)
  have hbt := hb.2.trans_lt ht.2
  refine ⟨b,⟨?_,hbt⟩,y,(le_max_left _ _).trans_lt hl,fun u hu => hy u ⟨hu.1,hu.2.trans hb.2⟩⟩
  by_contra! hh
  apply hl.not_ge
  rw [initial_eq P hb.1 hbt (by linarith)]
  apply (scalar_le_norm _ _).trans
  rw [finrank_euclideanSpace_fin]
  exact (mul_le_mul_of_nonneg_left (hk _ (by linarith) y) (sq_nonneg _)).trans (le_max_right _ _)

theorem record_samples (h : RealKappa F κ) (hi : StrictPIC2 (F.S.metric (-1)))
    (hm : isMaximalAtTerminalTime P.S 0 T) :
    ∃ (B : Samples n M) (τ Q : ℕ → ℝ) (hq : ∀ i, 0 < Q i),
      Tendsto Q atTop atTop ∧ (∀ i, τ i ∈ Ico 0 T) ∧
      (∀ i, (B.flow i).S.scalar 0 (B.point i) = 1) ∧
      ∀ i, (B.flow i).S.metric 0 = scaleMetric (Q i) (hq i) (P.S.metric (τ i)) := by
  choose τ ht p hp ha using fun i : ℕ => scalar_records P h hi hm ((i:ℝ)+1)
  let Q := fun i => metricScalarAt (P.S.metric (τ i)) (p i)
  have hq (i : ℕ) : 1 ≤ Q i := le_trans (by simp) (hp i).le
  have hq' (i : ℕ) : 0 < Q i := zero_lt_one.trans_le (hq i)
  have hτ (i : ℕ) : τ i ∈ Ico 0 T := ⟨le_trans (by norm_num) (ht i).1,(ht i).2⟩
  obtain ⟨K,hK,hb⟩ := h.bounded
  let D := K + (n:ℝ)^2 * 18
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hD : 0 < D := by unfold D; positivity
  have hu (i : ℕ) (u : ℝ) (h' : u ≤ τ i) (x : M) :
      rmNorm ((joined P).metric u) x ≤ Q i * D := by
    have h₁ := h'.trans_lt (ht i).2
    rcases le_or_gt 0 u with h₀|h₀
    · rw [joined_right P h₀]
      refine (((strict_forward P h hi ⟨h₀,h₁⟩).weak x).norm_le x).trans ?_
      refine le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (ha i u ⟨h₀,h'⟩ x) (by norm_num : (0:ℝ) ≤ 18)) (sq_nonneg _)) ?_
      change (n:ℝ)^2 * (18 * Q i) ≤ Q i * D
      unfold D
      linarith only [mul_nonneg (hq' i).le hK]
    rw [joined_left P h₁ (h₀.trans zero_lt_one)]
    exact (hb _ (by linarith) x).trans
      ((le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ (n:ℝ)^2 * 18)).trans
        (le_mul_of_one_le_left hD.le (hq i)))
  obtain ⟨B,he,hg⟩ := samples P hD p ht hq' hq hu
  have heq (i) : (B.flow i).S.metric 0 = scaleMetric (Q i) (hq' i) (P.S.metric (τ i)) := by
    rw [hg,zero_div,add_zero,joined_right P (hτ i).1]
  refine ⟨B,τ,Q,hq',tendsto_atTop_mono (fun i => (lt_add_one _).le.trans (hp i).le)
    tendsto_natCast_atTop_atTop,hτ,?_,heq⟩
  intro i
  change metricScalarAt ((B.flow i).S.metric 0) _ = _
  rw [heq,scalar_scale,he]
  exact inv_mul_cancel₀ (hq' i).ne'

end Forward

end Paper
end AncientKRF
end

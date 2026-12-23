import KRFRank.LimitRank
import KRFRank.ScaledRicci

/-! # Testing noncompactness at one fixed basepoint -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set

open DifferentialGeometry.Geometry.Metric.Convergence


open Whole DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
set_option backward.isDefEq.respectTransparency false

omit [ConnectedSpace M] in
theorem ScaledLower.not_euclidean {p : M} {T a : ℝ} (h : ScaledLower F p T a)
    (hn : 0 < n) (ht : 0 < T) (ha : 0 < a) : ¬ ComplexEuclidean F J p := by
  rintro ⟨m,hm,e,he,_,hg⟩
  rw [finrank_euclideanSpace_fin] at hm
  have hd : 0 < Module.finrank ℂ (CSpace m) := by
    rw [finrank_euclideanSpace_fin]
    omega
  let : Nontrivial (CSpace m) := Module.finrank_pos_iff.mp hd
  obtain ⟨v,hv⟩ := exists_ne (0 : CSpace m)
  have hr := ricciTensor_pullbackCross (F.S.metric (-T)) e 0 v v
  rw [hg (-T) (neg_nonpos.mpr ht.le),euclideanMetric_ricciTensor] at hr
  rw [← he] at h
  let w := mfderiv 𝓘(ℝ,CSpace m) (𝓡 n) e 0 v
  have hw : w ≠ 0 := by
    intro hz
    exact hv ((e.mfderivToContinuousLinearEquiv (by decide) 0).injective (hz.trans (map_zero _).symm))
  have hh := h w
  rw [← hr,mul_zero] at hh
  exact (mul_pos ha ((F.S.metric (-T)).pos _ w hw)).not_ge hh

/-- One point and an arbitrarily sparse unbounded set of times suffice. -/
theorem compact_of_frequent_lower (h : F.KappaSolution J κ) (p : M)
    {a : ℝ} (ha : 0 < a) (hf : ∃ᶠ T in atTop, ScaledLower F p T a) : CompactSpace M := by
  by_cases hn : n = 0
  · let : Subsingleton M := Whole.point (𝓡 n) M (by simpa using hn)
    exact isCompact_univ_iff.mp (Set.finite_univ.isCompact)
  choose T hT hl using fun i : ℕ => frequently_atTop.mp hf ((i:ℝ)+1)
  have ht (i) : 0 < T i := lt_of_lt_of_le (by positivity) (hT i)
  have hu : Tendsto T atTop atTop := tendsto_atTop_mono
    (fun i => (le_add_of_nonneg_right zero_le_one).trans (hT i)) tendsto_natCast_atTop_atTop
  rcases flat_or_marked_blowdown h p ht hu with hflat | ⟨_,_,c,u,W,hc⟩
  · exact ((hl 0).not_euclidean (Nat.pos_of_ne_zero hn) (ht 0) ha (hflat p)).elim
  let x := (space c).basepoint
  have hb : Slope.Lower (metric c 0) x a := by
    apply lower_limit c x
    refine Eventually.of_forall fun i => ?_
    rw [show compare c i x = _ from centered c i]
    exact (scaled_iff (ht (index c i))).mp (hl (index c i))
  rw [initial c] at hb
  apply (hc.compact_iff_rank h x).mpr
  have hd := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)
  refine hd.ge.trans ((hc.shrinker.kahler.rank_positive_iff x (hc.shrinker.bk x)).mpr ?_)
  intro v hv
  exact (mul_pos ha ((space c).metric.pos x v hv)).trans_le (hb v)

/-- The least scaled Ricci eigenvalue tends to zero at each fixed point.
The test direction is allowed to depend on the time. -/
theorem degenerates_at_point (h : F.KappaSolution J κ) (hc : ¬ CompactSpace M)
    (p : M) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ T : ℝ in atTop, ∃ v : TangentSpace (𝓡 n) p, v ≠ 0 ∧
      T * ricciTensor (F.S.metric (-T)) p v v < a * (F.S.metric (-T)).inner p v v := by
  have hx : ∀ᶠ T : ℝ in atTop, ¬ ScaledLower F p T a :=
    not_frequently.mp (fun hf => hc (compact_of_frequent_lower h p ha hf))
  filter_upwards [hx] with T hT
  unfold ScaledLower at hT
  push Not at hT
  obtain ⟨v,hv⟩ := hT
  exact ⟨v,by rintro rfl; simp at hv,hv⟩

end Backward
end AncientKRF
end

import FullKRF.WindowUniform
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.TimeContinuity.CovariantContinuity

/-! # Uniform scalar convergence at a marked point on each compact time interval -/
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

variable {n : ℕ} {κ b t : ℝ}
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {B : WindowSequence.{u} n κ}

namespace WindowExtraction
variable (c : WindowExtraction B)

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

theorem limit_jets [NeZero n] (hb : b < 0) (x : c.P.M) :
    ∃ D : ℝ, ∀ t ∈ Icc b 0, ∀ q ≤ 2, Bounds.metricCovDerivNorm q (c.S.metric t) c.P.metric x ≤ D := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hh (q : ℕ) := solution_metricCovDerivNorm_continuousOn_closed_interval c.S c.solves
    hb (fun _ h => h.2) (fun _ h => h.2) c.P.metric q x
  obtain ⟨d₀,h₀⟩ := isCompact_Icc.bddAbove_image (hh 0)
  obtain ⟨d₁,h₁⟩ := isCompact_Icc.bddAbove_image (hh 1)
  obtain ⟨d₂,h₂⟩ := isCompact_Icc.bddAbove_image (hh 2)
  refine ⟨max (max d₀ d₁) d₂,fun t ht q hq => ?_⟩
  interval_cases q
  · exact (h₀ (mem_image_of_mem _ ht)).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (h₁ (mem_image_of_mem _ ht)).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (h₂ (mem_image_of_mem _ ht)).trans (le_max_right _ _)

theorem uniform_scalar [NeZero n] (hb : b < 0) (x : c.P.M) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc b 0,
      |(B.S (c.index i)).scalar t (c.map i x) - c.S.scalar t x| < ε := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  obtain ⟨D,hD⟩ := c.limit_jets hb x
  obtain ⟨C,hC,hs⟩ := DifferentialGeometry.Geometry.Metric.Convergence.Curvature.exists_abs_metricScalarAt_sub_le
    c.P.metric (K := {x}) isCompact_singleton (1/2) (D+1) (by norm_num)
  obtain ⟨G,hG⟩ := c.extension
  let δ := min (ε/(3*C+1)) (1/(2*(n:ℝ)+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ * (3*C+1) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hn : (n:ℝ) * δ ≤ 1/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*(n:ℝ)+1)).mp
      (show δ ≤ 1/(2*(n:ℝ)+1) from min_le_right _ _)
    linarith
  have h1 : δ ≤ 1 := (min_le_right _ _).trans (div_le_self zero_le_one (by simp))
  filter_upwards [c.compact_point hG b x 2 δ hδ,hG {x} isCompact_singleton] with i hi hp t ht
  obtain ⟨U,ho,hu,hsrc,he⟩ := hp
  have hr := metricScalarAt_eq_of_partialDiffeomorph_inner (G i t)
    ((B.S (c.index i)).metric t) (c.chart i) ⟨U,ho⟩ hsrc (he t) (hu (mem_singleton x))
  change |metricScalarAt ((B.S (c.index i)).metric t) (c.chart i x) - metricScalarAt (c.S.metric t) x| < ε
  rw [← hr]
  have hl (v : TangentSpace (𝓡 n) x) :
      c.P.metric.inner x v v ≤ (c.S.metric t).inner x v v := by
    have h := c.monotone_metric ht.2 x v
    rwa [c.zero] at h
  have hp' (v : TangentSpace (𝓡 n) x) := metric_inner_self_nonneg c.P.metric x v
  have hg (v : TangentSpace (𝓡 n) x) :
      1/2 * c.P.metric.inner x v v ≤ (G i t).inner x v v := by
    have hdif := metricQuadFormDiff_le_metricDerivNorm (G i t) (c.S.metric t) c.P.metric x v
    have hdim : Module.finrank ℝ (TangentSpace (𝓡 n) x) = n := finrank_euclideanSpace_fin
    rw [hdim] at hdif
    have hmul := (mul_le_mul_of_nonneg_left (hi t ht 0 (by decide)).le
      (Nat.cast_nonneg n)).trans hn
    linarith [(abs_le.mp hdif).1,hl v,mul_le_mul_of_nonneg_right hmul (hp' v)]
  have hh (q : ℕ) (hq : q ≤ 2) : Bounds.metricCovDerivNorm q (G i t) c.P.metric x ≤ D+1 :=
    (covNorm_le_add q (G i t) (c.S.metric t) c.P.metric x).trans
      (add_le_add (hD t ht q hq) ((hi t ht q hq).le.trans h1))
  have hl' : ∀ y ∈ ({x} : Set c.P.M), ∀ v, 1/2 * c.P.metric.inner y v v ≤ (c.S.metric t).inner y v v := by
    rintro y (rfl : y = x) v
    linarith [hl v,hp' v]
  have hsum : (∑ q ∈ Finset.range 3, metricDerivNorm q (G i t) (c.S.metric t) c.P.metric x) ≤ 3*δ := by
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero]
    linarith [hi t ht 0 (by decide),hi t ht 1 (by decide),hi t ht 2 le_rfl]
  refine lt_of_le_of_lt (hs (G i t) (c.S.metric t) ?_ hl' ?_ ?_ x (mem_singleton x)) ?_
  · simpa only [Set.mem_singleton_iff,forall_eq] using hg
  · simpa only [Set.mem_singleton_iff,forall_eq] using hh
  · simp only [Set.mem_singleton_iff,forall_eq]
    exact fun q hq => (hD t ht q hq).trans (by linarith)
  · linarith [mul_le_mul_of_nonneg_left hsum hC.le]

end WindowExtraction

end Paper
end AncientKRF
end

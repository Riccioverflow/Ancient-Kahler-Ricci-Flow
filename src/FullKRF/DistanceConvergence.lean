import FullKRF.CompactPairs
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.MapDistance
import DifferentialGeometry.Geometry.Metric.Comparison.CompactBilipschitz
import DifferentialGeometry.Geometry.Metric.Distance.Scaling

/-! # Distance rigidity of a compact limit of rescaled copies of a fixed metric -/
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
namespace DistanceCharts
open DifferentialGeometry.Geometry.Metric.Convergence
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "Iₙ" => (𝓡 n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {H : SmoothRiemannianMetric (𝓡 n) N}
  [CompactSpace M] [ConnectedSpace M] [CompactSpace N] [ConnectedSpace N] [NeZero n]


omit [NeZero n] in
theorem uniform {g : ℕ → SmoothRiemannianMetric Iₙ M}
    (hc : MetricCPConvergenceOn univ 0 g G G) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ x y : M, |(riemannianEDistOf (g i) x y).toReal -
      (riemannianEDistOf G x y).toReal| < δ := by
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨d,h⟩ := exists_riemannianEDistOf_le_of_compact G
  let r := max 0 d
  let R := 3*r+1
  have hr : 0 ≤ r := le_max_left _ _
  have hR : 3*r < R := lt_add_one _
  have hx (x : M) : x ∈ riemannianClosedBallOf G p r :=
    (h p x).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have he : riemannianClosedBallOf G p R = univ := by
    apply eq_univ_of_forall
    intro x
    exact riemannianClosedBallOf_mono _ _ (by linarith : r ≤ R) (hx x)
  let D : PartialDiffeomorph Iₙ Iₙ M M ∞ :=
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl M
  have hh := MetricCPConvergenceOn.eventually_uniform_edist_toReal_of_pullback
    (M := fun _ => M) g (fun _ => D) p hr hR (by rw [he]; exact isCompact_univ)
    (gSeq := g) (gRef := G) (by rwa [he]) (Eventually.of_forall (fun _ _ _ => mem_univ _))
    (by
      refine Eventually.of_forall fun i x _ v => ?_
      change (g i).inner x v v = (g i).inner x (mfderiv Iₙ Iₙ id x v) (mfderiv Iₙ Iₙ id x v)
      rw [mfderiv_id]
      rfl) hd
  filter_upwards [hh] with i hi x y
  exact hi x (hx x) y (hx y)

omit [NeZero n] in
theorem equivalence {g : ℕ → SmoothRiemannianMetric Iₙ M} {Q : ℕ → ℝ}
    (hc : MetricCPConvergenceOn univ 0 g G G) (hQ : Tendsto Q atTop (𝓝 1))
    (he : ∀ᶠ i in atTop, ∃ e : M ≃ₘ⟮Iₙ,Iₙ⟯ N, ∃ hi : 0 < Q i, 1 ≤ Q i ∧
      g i = pullbackMetricCross (scaleMetric (Q i) hi H) e) :
    ∃ e : M ≃ N, ∀ x y, riemannianEDistOf H (e x) (e y) = riemannianEDistOf G x y := by
  let := inducedMetricSpace G
  let := inducedMetricSpace H
  suffices ∃ e : M ≃ N, ∀ x y, dist (e x) (e y) = dist x y by
    obtain ⟨e,h⟩ := this
    refine ⟨e,fun x y => ?_⟩
    change edist (e x) (e y) = edist x y
    rw [edist_dist,edist_dist,h]
  apply RealFactor.compact_isometry_of_pairs
  intro δ hd
  have hl : Tendsto (fun i => Real.sqrt (Q i)) atTop (𝓝 1) := by simpa using hQ.sqrt
  obtain ⟨i,hi,hg,e,hq,hq',heq⟩ := ((uniform hc hd).and
    ((hl.eventually (gt_mem_nhds (by linarith : (1:ℝ) < 1+δ))).and he)).exists
  refine ⟨e,e.symm,fun x y => ?_⟩
  have h₀ : 1 ≤ Real.sqrt (Q i) := by simpa using Real.sqrt_le_sqrt hq'
  have h₁ := hi x (e.symm y)
  rw [heq,riemannianEDistOf_pullbackMetricCross,e.apply_symm_apply,
    riemannianEDistOf_toReal_scaleMetric] at h₁
  change |Real.sqrt (Q i) * dist (e x) y - dist x (e.symm y)| < δ at h₁
  obtain ⟨ha,hb⟩ := abs_lt.mp h₁
  have hg' : Real.sqrt (Q i) < 1 + δ := hg
  constructor
  · nlinarith [dist_nonneg (x := e x) (y := y),dist_nonneg (x := x) (y := e.symm y)]
  · nlinarith [dist_nonneg (x := e x) (y := y)]

end DistanceCharts

end Paper
end AncientKRF
end

import FullKRF.WindowTensors
import FullKRF.VaryingVolume
import FullKRF.VolumeLimit

/-! # Volume comparison on fixed compact subsets for varying manifolds -/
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

def WindowSequence.Noncollapsing (B : WindowSequence.{u} n κ) : Prop :=
  ∀ i : ℕ, ∀ s ∈ Icc (-(i:ℝ)) 0, SliceNoncollapsed ((B.S i).metric s) κ

namespace WindowExtraction
variable (c : WindowExtraction B)

/-- The pullbacks control the scalar curvature uniformly on a compact set
and distort the metric by an arbitrarily small relative amount. -/
theorem close (ht : t ≤ 0) (K : Set c.P.M) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, Volume.Close (c.S.metric t) ((B.S (c.index i)).metric t)
      (c.chart i) K δ := by
  obtain ⟨G,hG,he⟩ := c.metrics ht
  let g := c.S.metric t
  have cp : MetricCPConvergenceOn K 2 G g g := hG K hK 2
  have sc := Metric.tendstoUniformlyOn_iff.mp (cp.tendstoUniformlyOn_metricScalarAt hK) δ hδ
  let m := (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)
  have hm : 0 ≤ m := by unfold m; positivity
  obtain ⟨N,hN⟩ := cp (δ/(m+1)) (by positivity)
  filter_upwards [sc,eventually_ge_atTop N,he K hK] with i hsc hi hh
  obtain ⟨U,hKU,hUs,heq⟩ := hh
  refine ⟨hKU.trans hUs,fun x hx => ⟨?_,?_⟩⟩
  · have hdist := hsc x hx
    change dist (metricScalarAt g x) (metricScalarAt (G i) x) < δ at hdist
    rw [Real.dist_eq,metricScalarAt_eq_of_partialDiffeomorph_inner (G i)
      ((B.S (c.index i)).metric t) (c.chart i) U hUs heq (hKU hx)] at hdist
    change metricScalarAt ((B.S (c.index i)).metric t) (c.chart i x) ≤ metricScalarAt g x + δ
    linarith [(abs_lt.mp hdist).1]
  · intro v
    have pt := CovariantDerivative.derivNorm_le_sup (I := 𝓡 n) hK (a := 0) (p := 2)
      (by decide) (G i) g g (x := x) hx
    have bound : m * metricDerivNorm 0 (G i) g g x ≤ δ := by
      refine (mul_le_mul_of_nonneg_left (pt.trans (hN i hi).le) hm).trans ?_
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (by positivity : 0 < m + 1)).mpr (by nlinarith)
    have diff := (metricQuadFormDiff_le_metricDerivNorm (G i) g g x v).trans
      (mul_le_mul_of_nonneg_right bound (metric_inner_self_nonneg g x v))
    rw [heq x (hKU hx) v v] at diff
    exact diff

theorem noncollapse_of_complete [NeZero n] (hn : B.Noncollapsing) (ht : t ≤ 0)
    (hc : RiemannianMetricComplete (c.S.metric t)) : SliceNoncollapsed (c.S.metric t) κ := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (-t)
  have hs (i : ℕ) : t ∈ Icc (-(c.index (i+k):ℝ)) 0 := by
    have hi : (k:ℝ) ≤ c.index (i+k) :=
      Nat.cast_le.mpr ((Nat.le_add_left _ _).trans (c.increasing.id_le (i+k)))
    exact ⟨by linarith,ht⟩
  apply Volume.pass_sequence (N := fun i => B.M (c.index (i+k))) _ hc
    (fun i => (B.S (c.index (i+k))).metric t)
    (fun i => hn _ t (hs i)) (fun i => c.chart (i+k))
  intro K hK δ hδ
  exact (tendsto_add_atTop_nat k).eventually (c.close ht K hK δ hδ)

end WindowExtraction

end Paper
end AncientKRF
end

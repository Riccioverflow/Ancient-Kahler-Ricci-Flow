import KRFEternal.Volume
import KRFEternal.Riemann
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence

/-!
# Uniform estimates on each compact set

Use the limit metric as reference in the zeroth-order norm. This
converts smooth convergence into relative quadratic form estimates.
The same extensions give uniform scalar curvature control.
-/
noncomputable section
open Set Filter Bundle Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open

universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : PointedFlowSeq.{u} (I := I)}
  {P : PointedRiemannianManifold.{u} (I := I)} {σ : ℕ → ℕ}

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

def Control (Φ : PointedCGHMaps X P σ) (φ : ℕ → ℕ)
    (g : ℝ → SmoothRiemannianMetric I P.M) : Prop :=
  ∀ t ∈ X.D.carrier, ∀ K : Set P.M, IsCompact K → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ k in atTop, AncientKRF.Volume.Close (g t) ((X.term (σ (φ k))).S.metric t)
      (Φ.partialDiffeomorph (φ k)) K δ

set_option maxHeartbeats 800000 in
theorem control (Φ : PointedCGHMaps X P σ)
    {R : SmoothRiemannianMetric I P.M} {bf : BumpFamily Φ} {hsrc : SourceIsSigmaCompact Φ}
    (htgt : TargetIsSigmaCompact Φ)
    {a b t₀ : ℝ} (h0 : t₀ ∈ Ioo a b)
    (hD : X.D = Analysis.TimeInterval.RealTimeInterval.openInterval a b t₀ h0)
    (co : OpenMetricConvergenceData Φ R bf hsrc a b t₀) :
    Control Φ co.φ co.gInf := by
  intro t ht K hK δ hδ
  have hto : t ∈ Ioo a b := by
    simpa only [hD, Analysis.TimeInterval.RealTimeInterval.openInterval] using ht
  obtain ⟨n,hn⟩ := Analysis.TimeInterval.RealTimeInterval.exists_window_nhds h0 hto
  have hw := mem_of_mem_nhds hn
  let G := fun k => gSeqExt Φ R bf hsrc (co.φ k) t
  let g := co.gInf t
  have cp : MetricCPConvergenceOn K 2 G g R := by
    intro ε hε
    obtain ⟨N,hN⟩ := (OpenMetricConvergenceData.atWindow Φ co n).convergence K hK 2 ε hε
    exact ⟨N, fun k hk => hN k hk t hw⟩
  have sc := Metric.tendstoUniformlyOn_iff.mp (cp.tendstoUniformlyOn_metricScalarAt hK) δ hδ
  let m := (Module.finrank ℝ E : ℝ)
  have hm : 0 ≤ m := by unfold m; positivity
  obtain ⟨N,hN⟩ := cp.change_reference hK g (δ/(m+1)) (by positivity)
  obtain ⟨B,hB⟩ := bf.grow_cover K hK
  have he := DifferentialGeometry.RicciFlow.Compactness.Fields.eventually_gSeqExt_eq_pullback
    Φ R bf hsrc K hK
  filter_upwards [sc, eventually_ge_atTop N, eventually_ge_atTop B,
    co.strictMono.tendsto_atTop.eventually he] with k hsc hk hb hh
  obtain ⟨U,_,hKU,hUs,heq⟩ := hh
  refine ⟨hKU.trans hUs, ?_⟩
  intro x hx
  constructor
  · have hdist := hsc x hx
    change dist (metricScalarAt g x) (metricScalarAt (gSeqExt Φ R bf hsrc (co.φ k) t) x) < δ at hdist
    rw [Real.dist_eq, gSeqExt_scalar Φ R bf hsrc htgt (co.φ k) t x
      (hB _ (hb.trans (co.strictMono.id_le k)) hx)] at hdist
    change (X.term (σ (co.φ k))).S.scalar t (Φ.map (co.φ k) x) ≤ metricScalarAt g x + δ
    linarith [(abs_lt.mp hdist).1]
  · intro v
    have pt := CovariantDerivative.derivNorm_le_sup (I := I) hK (a := 0) (p := 2)
      (by decide) (G k) g g (x := x) hx
    have bound : m * metricDerivNorm 0 (G k) g g x ≤ δ := by
      refine (mul_le_mul_of_nonneg_left (pt.trans (hN k hk).le) hm).trans ?_
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (by positivity : 0 < m + 1)).mpr (by nlinarith)
    have diff := (metricQuadFormDiff_le_metricDerivNorm (G k) g g x v).trans
      (mul_le_mul_of_nonneg_right bound (metric_inner_self_nonneg g x v))
    unfold G at diff
    rw [heq t x (hKU hx) v v] at diff
    exact diff

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open

import FullKRF.OpenKahler
import FullKRF.UnitEstimate

/-! # Lemma 3.14 for possibly incomplete Kähler Ricci flows -/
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


/-- Lemma 3.14. Constants come before the manifold and the interval. The
only compactness assumption concerns the closure of the given open ball.
We use real dimension n = 2m and the scalar normalization of H03. -/
theorem lemma_3_14_connected (hd : n = 2*m) {w : ℝ} (hw : 0 < w) :
    ∃ C τ : ℝ, 0 < C ∧ 0 < τ ∧
      ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
        [IsManifold (𝓡 n) ∞ X] [T2Space X] [SigmaCompactSpace X] [ConnectedSpace X]
        (S : SolutionFamily (I := 𝓡 n) (M := X)) (J : TangentJ (𝓡 n) X)
        (T : ℝ) (hT : 0 ≤ T),
        IsSolutionOn S (RealTimeInterval.closed (-T) 0 (neg_nonpos.mpr hT)) →
        (∀ t ∈ Icc (-T) 0, IsKahler (S.metric t) J) →
        (∀ t ∈ Icc (-T) 0, ∀ x, BKAt (S.metric t) J x) →
        ∀ (x₀ : X) (r₀ : ℝ), 0 < r₀ →
        IsCompact (closure (riemannianBallOf (S.metric 0) x₀ r₀)) →
        ENNReal.ofReal (w*r₀^n) ≤ riemannianVolumeMeasure (𝓡 n) X (S.metric 0)
          (riemannianBallOf (S.metric 0) x₀ r₀) →
        2*τ*r₀^2 ≤ T →
        ∀ x ∈ riemannianBallOf (S.metric 0) x₀ (r₀/4),
        ∀ t ∈ Icc (-τ*r₀^2) 0, S.scalar t x ≤ C/r₀^2 := by
  by_cases hn : 2 ≤ n
  · obtain ⟨d,A,hpos,hshort,hA,he⟩ :=
      UnitFlow.estimate.{u} hd hn (by positivity : 0 < w / 2^n)
    let : NeZero n := ⟨by omega⟩
    refine ⟨4*A,d/8,by positivity,by positivity,?_⟩
    intro X _ _ _ _ _ _ U I T hT hs hk hb x₀ R hR hc hv hl x hx t ht
    have hT' : 0 < T := lt_of_lt_of_le (by positivity) hl
    have h : LocalKahler U I T := ⟨hT',hs,hk,hb⟩
    have hq : (0:ℝ) < 4/R^2 := by positivity
    have hunit := h.quarter_zoom hR hw hc hv hx hpos hshort hl hq
    exact unzoom_scalar U x hR hq ht (he X _ I x hunit)
  · refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
    intro X _ _ _ _ _ _ U I T hT hs hk hb x₀ R hR hc hv hl x hx t ht
    have hf : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ 1 := by
      rw [finrank_euclideanSpace_fin]
      omega
    have hz : metricScalarAt (U.metric t) x = 0 := by
      apply metricScalarAt_eq_zero_of_ricciTensor_eq_zero
      intro v z
      rw [← metricRicciAt_apply_eq_ricciTensor]
      exact FlatModel.ricci_zero (g := U.metric t)
        (metricRm04At_eq_zero_of_finrank_le_one _ hf) x v z
    exact hz.trans_le (by positivity)

/-- The local estimate uses only the connected component containing the
center. No connectedness or completeness of the ambient manifold is needed. -/
theorem lemma_3_14 (hd : n = 2*m) {w : ℝ} (hw : 0 < w) :
    ∃ C τ : ℝ, 0 < C ∧ 0 < τ ∧
      ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
        [IsManifold (𝓡 n) ∞ X] [T2Space X] [SigmaCompactSpace X]
        (S : SolutionFamily (I := 𝓡 n) (M := X)) (J : TangentJ (𝓡 n) X)
        (T : ℝ) (hT : 0 ≤ T),
        IsSolutionOn S (RealTimeInterval.closed (-T) 0 (neg_nonpos.mpr hT)) →
        (∀ t ∈ Icc (-T) 0, IsKahler (S.metric t) J) →
        (∀ t ∈ Icc (-T) 0, ∀ x, BKAt (S.metric t) J x) →
        ∀ (x₀ : X) (r₀ : ℝ), 0 < r₀ →
        IsCompact (closure (riemannianBallOf (S.metric 0) x₀ r₀)) →
        ENNReal.ofReal (w*r₀^n) ≤ riemannianVolumeMeasure (𝓡 n) X (S.metric 0)
          (riemannianBallOf (S.metric 0) x₀ r₀) →
        2*τ*r₀^2 ≤ T →
        ∀ x ∈ riemannianBallOf (S.metric 0) x₀ (r₀/4),
        ∀ t ∈ Icc (-τ*r₀^2) 0, S.scalar t x ≤ C/r₀^2 := by
  by_cases hn : 2 ≤ n
  · let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    obtain ⟨C,τ,hC,hτ,h⟩ := lemma_3_14_connected.{u} hd hw
    refine ⟨C,τ,hC,hτ,?_⟩
    intro X _ _ _ _ _ S J T hT hs hk hb x₀ R hR hc hv hl x hx t ht
    let U := connectedComponentOpen (I := 𝓡 n) x₀
    let p : U := connectedComponentPoint (I := 𝓡 n) x₀
    have hclosed : IsClosed (U : Set X) := isClosed_connectedComponent
    let : ConnectedSpace U := connectedComponentOpen_connectedSpace (I := 𝓡 n) x₀
    let : SigmaCompactSpace U := hclosed.isClosedEmbedding_subtypeVal.sigmaCompactSpace
    let : IsManifold (𝓡 n) 1 X := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
    let : IsManifold (𝓡 n) 2 X := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
    let L : SolutionFamily (I := 𝓡 n) (M := U) :=
      ⟨fun s => (S.metric s).restrictOpen U⟩
    have hL : IsSolutionOn L (RealTimeInterval.closed (-T) 0 (neg_nonpos.mpr hT)) :=
      DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.isSolutionOn_restrictOpen
        S hs U
    have him (r : ℝ) : riemannianBallOf (S.metric 0) x₀ r =
        Subtype.val '' riemannianBallOf (L.metric 0) p r :=
      riemannianBallOf_eq_image_restrictOpen_of_isClosed (S.metric 0) U hclosed p r
    have hc' : IsCompact (closure (riemannianBallOf (L.metric 0) p R)) := by
      have hc₁ : IsCompact ((Subtype.val : U → X) ⁻¹' closure (riemannianBallOf (S.metric 0) x₀ R)) :=
        hclosed.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage hc
      apply hc₁.of_isClosed_subset isClosed_closure
      apply closure_minimal _ (isClosed_closure.preimage continuous_subtype_val)
      intro y hy
      exact subset_closure (show y.val ∈ riemannianBallOf (S.metric 0) x₀ R by
        rw [him]
        exact mem_image_of_mem _ hy)
    have hv' : ENNReal.ofReal (w*R^n) ≤ riemannianVolumeMeasure (𝓡 n) U (L.metric 0)
        (riemannianBallOf (L.metric 0) p R) := by
      apply hv.trans
      exact (riemannianVolumeMeasure_ball_restrictOpen_eq_of_subset (S.metric 0) U p R
        (by rw [show p.val = x₀ from rfl,him]; exact fun _ ⟨z,_,hz⟩ => hz ▸ z.property)).ge
    rw [him] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    have hbound := h U L (restrictComplex J U) T hT hL
      (fun s h => open_kahler (hk s h) U) (fun s h y => open_bk U y (hb s h y.val))
      p R hR hc' hv' hl z hz t ht
    change metricScalarAt ((S.metric t).restrictOpen U) z ≤ C/R^2 at hbound
    rw [RicciRestriction.metricScalarAt_restrictOpen] at hbound
    exact hbound
  · refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
    intro X _ _ _ _ _ U I T hT hs hk hb x₀ R hR hc hv hl x hx t ht
    have hf : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ 1 := by
      rw [finrank_euclideanSpace_fin]
      omega
    have hz : metricScalarAt (U.metric t) x = 0 := by
      apply metricScalarAt_eq_zero_of_ricciTensor_eq_zero
      intro v z
      rw [← metricRicciAt_apply_eq_ricciTensor]
      exact FlatModel.ricci_zero (g := U.metric t)
        (metricRm04At_eq_zero_of_finrank_le_one _ hf) x v z
    exact hz.trans_le (by positivity)

end Paper
end AncientKRF
end

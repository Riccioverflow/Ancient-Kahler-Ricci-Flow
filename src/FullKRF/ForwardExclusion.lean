import FullKRF.ForwardGlobal
import FullKRF.ForwardRestart
import FullKRF.DistanceSmooth
import FullKRF.DistanceSpeed
import FullKRF.DistanceConvergence

/-! # A compact endpoint limit carrying the initial metric cannot occur at maximal time -/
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
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

namespace Forward

variable [NeZero n] [CompactSpace M] {T u : ℝ}

omit [SigmaCompactSpace M] in
theorem maximal_le (P : FlowTo G T) (h : isMaximalAtTerminalTime P.S 0 T) (Q : FlowTo G u) :
    u ≤ T := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  by_contra! hlt
  apply h
  refine ⟨u-T,sub_pos.mpr hlt,?_⟩
  rw [add_sub_cancel]
  refine ⟨Q.time_pos,Q.S,Q.isSolution,?_⟩
  intro t ht
  have he := flow_to_eq P Q ht.1 ht.2 (ht.2.trans hlt)
  refine ⟨he,?_,?_⟩
  · simp only [SolutionFamily.connection,he]
  · simp only [SolutionFamily.ricci,he]

variable [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)] {B : Samples n M}

theorem Extract.no_extension (c : Extract B) (P : FlowTo G T)
    (h : isMaximalAtTerminalTime P.S 0 T) (hlim : CompactSpace c.P.M)
    {Q : ℕ → ℝ} (hq : ∀ i, 0 < Q i) (hq' : ∀ i, 1 ≤ Q i) (hl : Tendsto Q atTop (𝓝 1))
    (hi : ∀ i, (B.flow i).S.metric (-T) = scaleMetric (Q i) (hq i) G) : False := by
  let : ConnectedSpace c.P.M := c.connected
  have hT := P.time_pos
  obtain ⟨g,hg,hpull⟩ := c.smooth_global hlim (neg_nonpos.mpr hT.le)
  obtain ⟨e,he⟩ := DistanceCharts.equivalence (H := G) (hg 0)
    (hl.comp c.increasing.tendsto_atTop) (by
      filter_upwards [hpull] with i hi'
      obtain ⟨f,hf⟩ := hi'
      rw [hi] at hf
      exact ⟨f,hq _,hq' _,hf⟩)
  have hinv (x y : M) : riemannianEDistOf (c.S.metric (-T)) (e.symm x) (e.symm y) =
      riemannianEDistOf G x y := by
    rw [← he,e.apply_symm_apply,e.apply_symm_apply]
  obtain ⟨d,hd⟩ := DistanceCharts.diffeomorph hinv
  have h₀ : (relocate (c.ancient hlim) d).S.metric (-T) = G := by
    change pullbackMetricCross (c.S.metric (-T)) d = _
    apply DistanceCharts.metric
    rw [hd]
    exact hinv
  have hh := restart (relocate (c.ancient hlim) d) hT
  rw [h₀] at hh
  obtain ⟨u,hu,⟨L⟩⟩ := hh
  exact hu.not_ge (maximal_le P h L)

end Forward

end Paper
end AncientKRF
end

import FullKRF.ShortScale
import FullKRF.NormalData
import DifferentialGeometry.Geometry.Exponential.FiniteMetric.SmoothAgreement

/-! # Normal balls under Ricci, curvature and volume bounds -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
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
namespace ShortArc
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open MeasureTheory
attribute [local instance] Radius.measurableE Radius.borelE
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
variable [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))] {K r : ℝ}


open DifferentialGeometry.Geometry.Exponential
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup TensorField.tangentSpaceNormedSpace
variable [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)]

theorem from_bounds (hg : RiemannianMetricComplete G)
    (hrm : ∀ x, rmNorm G x ≤ K)
    (hrc : ∀ x v, 0 ≤ ricciTensor G x v v)
    (hvol : ∀ x, ENNReal.ofReal κ * ENNReal.ofReal s ^ (Module.finrank ℝ 𝔼) ≤
      riemannianVolumeMeasure (𝓡 n) M G (riemannianBallOf G x s))
    (hr : 0 < r) (hs : r < s) (ratio : Radius.Ratio 𝔼 r κ s) (hk : 0 < K)
    (hpi : 8*s ≤ Real.pi / Real.sqrt K) (he : Radius.Small (Module.finrank ℝ 𝔼) s K) :
    Nonempty (NormalData G r) := by
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨G.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle 𝔼 (fun x : M => TangentSpace (𝓡 n) x) :=
    ⟨⟨G.inner,G.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let _ : PseudoEMetricSpace M := inferInstance
  let _ : CompleteSpace M := hg.complete
  let hE : IsMetricNorm (I := 𝓡 n) G :=
    fun x w => tensor0SBundle_enorm_eq_riemannianBundle_enorm G x w
  have ric : BonnetMyers.RicciBoundedBelow G
      (-(((Module.finrank ℝ 𝔼 - 1 : ℕ) : ℝ) * (0:ℝ)^2)) := by
    intro y v
    simpa using hrc y v
  have small (p : M) :
      ∀ y, riemannianEDist (𝓡 n) p y < ENNReal.ofReal (8*s) → rmNorm G y ≤ K :=
    fun y _ => hrm y
  have hinj (p : M) : InjOn (intrinsicFramedExp G hE p) (Metric.ball 0 r) := by
    have hv := hvol p
    have inj := intrInj_ge_vol_of_ball G hE p (ρ:=8*s) (R:=8*s) (r₀:=s) (s:=s) (q:=0)
      hk (by linarith) le_rfl hpi (small p) he (by linarith) (by linarith) (by linarith)
      (by linarith) le_rfl ric hv
    exact Comparison.InjectivityRadius.intrinsicInjOn_ball G hE p (r:=r)
      (lt_of_lt_of_le ratio inj)
  refine ⟨{
    exp := fun q => expMapIntrinsic G hE q.proj q.snd
    smooth := Bundle.ContMDiffRiemannianMetric.contMDiff_expMapIntrinsic_tangentBundle G hE
    zero := fun p => expMapIntrinsic_zero G hE p
    frame := fun p => (NormalCoordinates.normalFrame G p).toLinearEquiv
    norm := fun p => NormalCoordinates.normalFrame_sqrt G p
    localDiff := fun p => Jacobi.intrinsicFrame_localOn_of_gronwall G hE p hk.le
      (show r ≤ 8*s by linarith) (small p) (fun a ha had => he a ha (by linarith))
    inj := hinj
    image := ?_ }⟩
  intro p
  change intrinsicFramedExp G hE p '' Metric.ball 0 r = _
  rw [intrinsicFramedExp_image_ball]
  ext y
  change edist y p < ENNReal.ofReal r ↔ riemannianEDistOf G p y < ENNReal.ofReal r
  rw [edist_comm, IsRiemannianManifold.out (I := 𝓡 n),riemannianEDistOf_eq_riemannianEDist G hE]

end ShortArc

end Paper
end AncientKRF
end

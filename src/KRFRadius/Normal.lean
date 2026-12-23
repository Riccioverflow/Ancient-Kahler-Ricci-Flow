import KRFRadius.Scale
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius
open DifferentialGeometry.Geometry.Comparison.Volume.Bishop
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

namespace AncientKRF
namespace Radius
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M} {κ D s K : ℝ}

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup TensorField.tangentSpaceNormedSpace
attribute [local instance] measurableE borelE
local notation "N" => Module.finrank ℝ E
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [CompleteSpace E] [T2Space (TangentBundle I M)] [ConnectedSpace M]

set_option maxHeartbeats 650000 in
theorem normal (g : SmoothRiemannianMetric I M) (hE : IsMetricNorm (I:=I) g) (x : M)
    (hd : 0 < D) (hs : D < s) (ratio : Ratio E D κ s) (hk : 0 < K)
    (hpi : 8*s ≤ Real.pi / Real.sqrt K) (he : Small N s K)
    (hrm : ∀ y, riemannianEDist I x y < ENNReal.ofReal (8*s) → rmNorm g y ≤ K)
    (hr : ∀ y v, 0 ≤ ricciTensor g y v v)
    (hvol : ENNReal.ofReal κ * (ENNReal.ofReal s)^N ≤
      riemannianVolumeMeasure I M g { y | riemannianEDist I x y < ENNReal.ofReal s }) :
    ∃ F : E → M, Radial.Chart g F D ∧ F '' Metric.ball 0 D = riemannianBallOf g x D := by
  have ric : BonnetMyers.RicciBoundedBelow g (-(((N - 1 : ℕ) : ℝ) * (0:ℝ)^2)) := by
    intro y v
    simpa using hr y v
  have inj := intrInj_ge_vol_of_ball g hE x (ρ:=8*s) (R:=8*s) (r₀:=s) (s:=s) (q:=0)
    hk (by linarith) le_rfl hpi hrm he (by linarith) (by linarith) (by linarith)
    (by linarith) le_rfl ric hvol
  have hinj := Comparison.InjectivityRadius.intrinsicInjOn_ball g hE x (r:=D)
    (lt_of_lt_of_le ratio inj)
  refine ⟨intrinsicFramedExp g hE x,⟨intrinsicFrame_smooth g hE x,
    Jacobi.intrinsicFrame_localOn_of_gronwall g hE x hk.le (show D ≤ 8*s by linarith)
      hrm (fun a ha had => he a ha (by linarith)), hinj, ?_⟩,?_⟩
  · intro z hz v
    have hz' : ‖z‖ < D := by simpa using hz
    have hu : ‖z‖ < 8*s := by linarith
    exact Jacobi.intrinsicFrameMetric_bounds_of_gronwall g hE x hk.le hrm hu
      (he ‖z‖ (norm_nonneg _) hu.le) v
  rw [intrinsicFramedExp_image_ball]
  ext y
  change edist y x < ENNReal.ofReal D ↔ riemannianEDistOf g x y < ENNReal.ofReal D
  rw [edist_comm, IsRiemannianManifold.out (I:=I), riemannianEDistOf_eq_riemannianEDist g hE]

end Radius
end AncientKRF

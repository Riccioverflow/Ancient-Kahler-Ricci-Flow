import KRFSlope.Line

/-! # A uniform first derivative estimate at the moving centers. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.TimeInterval
open FiberMetric Curvature.Bounds

namespace AncientKRF
namespace Slope
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}
  {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}

local notation "N" => Module.finrank ℝ E

open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "vel" => fun (γ : ℝ → M) (s : ℝ) => mfderiv 𝓘(ℝ,ℝ) I γ s 1

open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

omit [CompleteSpace E] in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup TensorField.tangentSpaceNormedSpace in
theorem segment [ConnectedSpace M] [T2Space (TangentBundle I M)] (hg : RiemannianMetricComplete g)
    (x p : M) (hr : 1 ≤ (riemannianEDistOf g p x).toReal) :
    ∃ (γ : ℝ → M) (L : ℝ), 1 ≤ L ∧ γ 0 = x ∧ γ L = p ∧
      ContMDiff 𝓘(ℝ,ℝ) I ∞ γ ∧ IsGeodesic g γ ∧ ∀ t, g.inner (γ t) (vel γ t) (vel γ t) = 1 := by
  have hx : x ≠ p := by
    rintro rfl
    norm_num [riemannianEDistOf_self] at hr
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace M := inferInstance
  let _ : CompleteSpace M := hg.complete
  let hE : IsMetricNorm (I := I) g := fun y w =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm g y w
  obtain ⟨γ,L,hl,hx,hp,hs,he,hu,_,hd⟩ :=
    exists_smooth_unit_speed_minimizing_geodesic_between_points_of_ne g hE x p hx
  refine ⟨γ,L,?_,hx,hp,hs,he,hu⟩
  rw [riemannianEDistOf_comm] at hr
  change 1 ≤ (riemannianEDist I x p).toReal at hr
  rwa [hd,ENNReal.toReal_ofReal hl.le] at hr

omit [CompleteSpace E] [FiniteDimensional ℝ E] [NeZero N] [SigmaCompactSpace M] [I.Boundaryless] [T2Space M] in
theorem test {x : M} (v w : TangentSpace I x) (hw : g.inner x w w = 1)
    {δ : ℝ} (hp : 0 < δ) (hv : δ ≤ g.inner x v w) : δ^2 ≤ g.inner x v v := by
  have hq := metric_inner_self_nonneg g x (v - δ • w)
  simp only [map_sub, map_smul, sub_apply, smul_apply,
    smul_eq_mul, hw, g.symm x w v] at hq
  nlinarith [mul_le_mul_of_nonneg_left hv hp.le]

end Slope
end AncientKRF

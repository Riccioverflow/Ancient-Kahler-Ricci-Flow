import KRFRank.RicciEqual
import KRFRank.RicciRange
import KRFRank.EinsteinScale
import KRFFields.Local

/-! # Constant scalar curvature forces an Einstein metric on the positive branch -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

variable [ConnectedSpace M]

omit [BoundarylessManifold I M] in
theorem scalar_constant (hz : ∀ y, gradientFun g (metricScalarAt g) y = 0) (x y : M) :
    metricScalarAt g x = metricScalarAt g y := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
  have hd : MDifferentiable I 𝓘(ℝ,ℝ) (metricScalarAt g) :=
    (metricScalar_smooth g).mdifferentiable (by simp)
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace (f := metricScalarAt g)
    (isLocallyConstant_of_mfderiv_eq_zero hd ?_) x y
  intro p
  apply ContinuousLinearMap.ext
  intro v
  change mvfderiv (I := I) (metricScalarAt g) p v = 0
  rw [← inner_gradientFun,hz,map_zero]
  rfl

omit [ConnectedSpace M] in
theorem einstein_of_sharp_trace (hk : IsKahler g J) (hd : Module.finrank ℝ E = 4)
    {c : ℝ} (hr : ∀ y : M, metricScalarAt g y = 4*c)
    (hb : ∀ y : M, ∀ z, g.inner y z z = 1 → ricciTensor g y z z ≤ c) :
    Einstein g c := by
  intro y z w
  by_cases hz : z = 0
  · simp [hz]
  obtain ⟨r,hr',hv⟩ := unit_scale hz g
  obtain ⟨v,he⟩ := extend_unit hk hd hv
  have h₁ : g.inner y v v = 1 := by simpa using he.orth 2 2
  have h₂ : metricScalarAt g y =
      2 * (ricciTensor g y (r • z) (r • z) + ricciTensor g y v v) := he.scalar_lines hk hd
  have hm : ricciTensor g y (r • z) (r • z) = c := by
    linarith only [h₂,hr y,hb y _ hv,hb y v h₁]
  have ht := ric_eigen hv hm (hb y) w
  simp only [map_smul,smul_apply,smul_eq_mul] at ht
  rw [mul_left_comm c r] at ht
  exact mul_left_cancel₀ hr'.ne' ht

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] {F : AncientFlow I M}

theorem einstein_of_scalar [CompactSpace M] (hk : F.Kahler J)
    (hd : Module.finrank ℝ E = 4) {t : ℝ} (ht : t ≤ 0)
    (hz : ∀ y, gradientFun (F.S.metric t) (F.S.scalar t) y = 0)
    (hp : ∀ x : M, ∀ u v, Adapted (F.S.metric t) J x ![u,J x u,v,J x v] →
      0 < bisec (paperRm (F.S.metric t) x) (J x) u v) :
    ∃ l, Einstein (F.S.metric t) l := by
  obtain ⟨x,a,ha,hb⟩ := ric_max hk ht hd
  obtain ⟨b,he⟩ := extend_unit (hk t ht) hd ha
  let g := F.S.metric t
  let c := ricciTensor g x a a
  have heq : ricciTensor g x b b = c :=
    he.ricci_equal (hk t ht) hd (F.complete _ ht) rfl hb hz (hp x a b he)
  have h₁ : metricScalarAt g x = 2 * (c + ricciTensor g x b b) := he.scalar_lines (hk t ht) hd
  refine ⟨c,einstein_of_sharp_trace (hk t ht) hd ?_ hb⟩
  intro y
  exact (scalar_constant (g := g) hz y x).trans (by linarith only [h₁,heq])

end AncientKRF.TwoPlanes
end

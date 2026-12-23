import KRFDescent.Cross
import DifferentialGeometry.Geometry.Connection.ChartFrame.OrthonormalBasis
import DifferentialGeometry.Geometry.Metric.Convergence.Defs
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.MetricConstant
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype

/-! # Definitions 2.12 and 3.7 with the prescribed domains and norms -/
noncomputable section
open Bundle Manifold Set TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Metric.TensorInner

namespace AncientKRF
namespace Paper
set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ D H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric I' N}
  {J : TangentJ I M} {J' : TangentJ I' N} {x : M} {y : N} {ε : ℝ}

/-- Common comparison map in Definitions 2.12 and 3.7. Closures in the
two radius conditions are ambient closures, on both sides of the map. -/
structure PointedComparison (g : SmoothRiemannianMetric I M) (x : M)
    (h : SmoothRiemannianMetric I' N) (y : N) (ε : ℝ) where
  positive : 0 < ε
  U : Opens M
  V : Opens N
  source_inner : riemannianBallOf g x (ε⁻¹-ε) ⊆ (U : Set M)
  target_inner : riemannianBallOf h y (ε⁻¹-ε) ⊆ (V : Set N)
  source_outer : closure (U : Set M) ⊆ riemannianBallOf g x ε⁻¹
  target_outer : closure (V : Set N) ⊆ riemannianBallOf h y ε⁻¹
  source_point : x ∈ U
  φ : U ≃ₘ⟮I,I'⟯ V
  pointed : (φ ⟨x,source_point⟩).val = y

namespace PointedComparison
variable (C : PointedComparison g x h y ε)

def reference : SmoothRiemannianMetric I C.U := g.restrictOpen C.U

def pulled : SmoothRiemannianMetric I C.U := pullbackMetricCross (h.restrictOpen C.V) C.φ

/-- The zeroth term is the squared norm of the metric difference. -/
def errorSq (z : C.U) : ℝ :=
  metricDerivNorm 0 C.pulled C.reference C.reference z ^ 2 +
    ∑ i ∈ Finset.range ⌊ε⁻¹⌋₊, Bounds.metricCovDerivNorm (i+1) C.pulled C.reference z ^ 2

def complexDiff (J : TangentJ I M) (J' : TangentJ I' N) : TangentJ I C.U :=
  let A : TangentJ I C.U := fun z => J z.val
  fun z => Descent.cross C.φ (fun w => J' w.val) z - A z

/-- Squared Hilbert-Schmidt norm in the source metric. -/
def complexSq (J : TangentJ I M) (J' : TangentJ I' N) (z : C.U) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    let w := C.complexDiff J J' z (smoothOrthoFrameBasis C.reference z i)
    C.reference.inner z w w

theorem errorSq_nonneg (z : C.U) : 0 ≤ C.errorSq z :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [FiniteDimensional ℝ D] [T2Space N] in
theorem complexSq_nonneg (J : TangentJ I M) (J' : TangentJ I' N) (z : C.U) :
    0 ≤ C.complexSq J J' z := by
  apply Finset.sum_nonneg
  intro i _
  let w := C.complexDiff J J' z (smoothOrthoFrameBasis C.reference z i)
  by_cases hw : w = 0
  · change 0 ≤ C.reference.inner z w w
    rw [hw,map_zero]
  exact (C.reference.pos z w hw).le

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ D] [T2Space N] in
theorem target_point : y ∈ C.V := by
  have hmem : (C.φ ⟨x,C.source_point⟩).val ∈ C.V := (C.φ ⟨x,C.source_point⟩).property
  rwa [C.pointed] at hmem

end PointedComparison

/-- Definition 2.12. A pointwise upper bound on the whole open set
expresses the uniform supremum bound, even on a noncompact domain. -/
def RealClose (g : SmoothRiemannianMetric I M) (x : M)
    (h : SmoothRiemannianMetric I' N) (y : N) (ε : ℝ) : Prop :=
  ∃ C : PointedComparison g x h y ε, ∀ z : C.U, C.errorSq z ≤ ε^2

/-- Definition 3.7, using the same map and a single sum-of-squares bound. -/
def KahlerClose (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (x : M)
    (h : SmoothRiemannianMetric I' N) (J' : TangentJ I' N) (y : N) (ε : ℝ) : Prop :=
  IsKahler g J ∧ IsKahler h J' ∧
    ∃ C : PointedComparison g x h y ε, ∀ z : C.U, C.complexSq J J' z + C.errorSq z ≤ ε^2

theorem KahlerClose.real (a : KahlerClose g J x h J' y ε) :
    RealClose g x h y ε := by
  obtain ⟨_,_,C,hC⟩ := a
  exact ⟨C,fun z => (le_add_of_nonneg_left (C.complexSq_nonneg J J' z)).trans (hC z)⟩

end Paper
end AncientKRF
end

import KRFRank.PairPositive
import KRFRank.MixedReaction

/-! # The curvature quadratic form on a difference of line bivectors -/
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


/-- Positive values for the Riemann tensor correspond to negative values
of the curvature operator in the sign convention of the paper. -/
def onPair (J : TangentJ I M) (x : M) (u v : TangentSpace I x) (A : T₄ x) : ℝ :=
  A (vec4 u (J x u) u (J x u)) + A (vec4 v (J x v) v (J x v)) -
  2 * A (vec4 u (J x u) v (J x v))

def weight (g : SmoothRiemannianMetric I M) (x : M) (u v : TangentSpace I x) : ℝ :=
  g.inner x u u + g.inner x v v

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem onPair_rm (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    (x : M) (u v : TangentSpace I x) :
    onPair J x u v (metricRm04 g x) = -difference (paperRm g x) (J x) u v := by
  simp only [onPair,difference,bisec,paperRm,metricRm04StandardAt_apply,metricRm04_apply]
  ring

omit [CompleteSpace E] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem pair_scale (A : T₄ x) (a b : ℝ) (y z : TangentSpace I x) :
    A (vec4 (a • y) (J x (a • y)) (b • z) (J x (b • z))) =
      a^2 * b^2 * A (vec4 y (J x y) z (J x z)) := by
  let c : Fin 4 → ℝ := ![a,a,b,b]
  let W := vec4 (I := I) y (J x y) z (J x z)
  have hv : vec4 (I := I) (a • y) (J x (a • y)) (b • z) (J x (b • z)) =
      fun i => c i • W i := by
    rw [map_smul,map_smul]
    funext i
    fin_cases i <;> rfl
  rw [hv]
  have ht := A.toMultilinearMap.map_smul_univ c W
  have he : (∏ i, c i) = a^2*b^2 := by
    rw [Fin.prod_univ_four]
    change a*a*b*b = _
    ring
  simp only [RingHom.id_apply,he,smul_eq_mul] at ht
  exact ht

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem pair_combination (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (a u c v : TangentSpace I x) :
    curvatureQuadraticCombination g (metricRm04 g) x (vec4 a u c v) =
      reaction4 (paperRm g x) b a u c v := by
  simp only [curvatureQuadraticCombination, ContMDiffSection.coe_add, ContMDiffSection.coe_sub,
    Pi.add_apply, Pi.sub_apply, add_apply, TensorField.Tensor0SSpace.sub_apply]
  rw [pairing g x b hb curvatureQuadraticPairingPermutationZeroOneTwoThree
    (vec4 a u c v) a u c v (by intros e f; funext j; fin_cases j <;> rfl)
    (by intros e f; funext j; fin_cases j <;> rfl)]
  rw [pairing g x b hb curvatureQuadraticPairingPermutationZeroOneThreeTwo
    (vec4 a u c v) a u v c (by intros e f; funext j; fin_cases j <;> rfl)
    (by intros e f; funext j; fin_cases j <;> rfl)]
  rw [pairing g x b hb curvatureQuadraticPairingPermutationZeroTwoOneThree
    (vec4 a u c v) a c u v (by intros e f; funext j; fin_cases j <;> rfl)
    (by intros e f; funext j; fin_cases j <;> rfl)]
  rw [pairing g x b hb curvatureQuadraticPairingPermutationZeroThreeOneTwo
    (vec4 a u c v) a v u c (by intros e f; funext j; fin_cases j <;> rfl)
    (by intros e f; funext j; fin_cases j <;> rfl)]
  simp only [reaction4,Finset.sum_add_distrib, Finset.sum_sub_distrib]

end AncientKRF.TwoPlanes
end

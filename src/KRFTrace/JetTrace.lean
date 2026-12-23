import KRFTrace.Gram
import KRFTrace.Scalar

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Harnack.Rigidity
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets DifferentialGeometry.Analysis.Calculus
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

open Data
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {t d : ℝ} {x : M} {G Z : ℝ → M → ι → ι → ℝ}

structure GramJet (S : SolutionFamily (I := I) (M := M)) (t : ℝ) (x : M)
    (G : ℝ → M → ι → ι → ℝ) (d : ℝ) : Prop where
  normal : ∀ i j, G t x i j = if i = j then 1 else 0
  jet : ∀ i j, ScalarJet S t x (fun r y => G r y i j) (d * G t x i j)
  flat : ∀ i j, gradientFun (S.metric t) (fun y => G t y i j) x = 0

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem GramJet.poly (h : GramJet S t x G d) {R : ι → ι → ℝ}
    (k : ∀ i j, ScalarJet S t x (fun r y => Z r y i j) (R i j)) :
    ScalarJet S t x (fun r y => polynomial (G r y) (Z r y))
      ((∑ i, R i i) - d * ∑ i, Z t x i i) := by
  have a := scale 2 (total fun i => k i i)
  have b := total fun i => total fun j => (k i j).mul (h.jet i j) (h.flat i j)
  have hq := minus a b
  have eq (i j) :
      R i j * G t x i j + Z t x i j * (d * G t x i j) =
        if i = j then R i i + d * Z t x i i else 0 := by
    rw [h.normal]
    split
    · subst j; ring
    · ring
  simp only [eq,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_add_distrib,
    ← Finset.mul_sum] at hq
  rw [show (∑ i, R i i) - d * ∑ i, Z t x i i =
      2 * (∑ i, R i i) - ((∑ i, R i i) + d * ∑ i, Z t x i i) by ring]
  simpa only [polynomial,mul_comm (Z _ _ _ _) (G _ _ _ _)] using hq

omit [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem GramJet.adjust (h : GramJet S t x G d) :
    ScalarJet S t x (fun r y => correction (G r y)) 0 ∧
    gradientFun (S.metric t) (fun y => correction (G t y)) x = 0 ∧
    correction (G t x) = 1 := by
  have e : G t x = (fun i j => if i = j then 1 else 0) :=
    funext fun i => funext fun j => h.normal i j
  have z : correction (G t x) = 1 := by rw [e,correction_id]
  have p := h.poly h.jet
  have q := minus (constant S t x 1) (minus (constant S t x (∑ _ : ι, (1:ℝ))) p)
  rw [← Finset.mul_sum,sub_self,sub_zero,sub_zero] at q
  refine ⟨q,gradientFun_eq_zero_of_isLocalMax _ ?_ q.reg.first.self_of_nhds,z⟩
  exact Filter.Eventually.of_forall fun y => (correction_le (G t y)).trans_eq z.symm


end Harnack.Rigidity
end AncientKRF

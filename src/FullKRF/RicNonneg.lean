import KRFPropagation.Detect
import KRFPropagation.Visible

/-! # Ricci estimates for a nonnegative Ricci tensor
Adapted from H03 KRFSplitting.{RicciNull,Eigen}, KRFRadial.Metric and
KRFPropagation.Evolution. The metric fiber eigenframe argument derives from
DifferentialGeometry/Geometry/Curvature/CurvatureRicciContraction.lean
(Apache-2.0, see DifferentialGeometry-LICENSE and DifferentialGeometry-NOTICE).
-/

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
  {g : SmoothRiemannianMetric I M}

namespace RealPropagation
open Propagation
open Harnack hiding clock penalty
open Harnack.Height Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 1100000
def RicNonneg (g : SmoothRiemannianMetric I M) (x : M) : Prop :=
  ∀ v : TangentSpace I x, 0 ≤ metricRicciAt g x (vec2 v v)

def Nonneg [SigmaCompactSpace M] (F : AncientFlow I M) : Prop :=
  ∀ t ≤ 0, ∀ x, RicNonneg (F.S.metric t) x

omit [I.Boundaryless] in
theorem RicNonneg.eigenframe (h : RicNonneg g x) :
    ∃ (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
      (ρ : Fin (Module.finrank ℝ E) → ℝ),
      (∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) ∧
      (∀ i, ricEndoRaisedFib g x (e i) = ρ i • e i) ∧
      (∀ i, 0 ≤ ρ i) ∧ ∑ i, ρ i = metricScalarAt g x := by
  classical
  let D := (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ _ _
      D.toCore
  let : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  let T : TangentSpace I x →ₗ[Real] TangentSpace I x :=
    (ricEndoRaisedFib (I := I) g x).toLinearMap
  have hT : T.IsSymmetric := by
    intro X Y
    rw [DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D (T X) Y,
      DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D X (T Y)]
    change g.inner x (ricEndoRaisedFib (I := I) g x X) Y =
      g.inner x X (ricEndoRaisedFib (I := I) g x Y)
    rw [inner_ricEndoRaisedFib (I := I) (M := M),
      g.symm x X, inner_ricEndoRaisedFib (I := I) (M := M),
      ricciTensor_symm (I := I) g x X Y]
  let n := Module.finrank Real E
  have hn : Module.finrank Real (TangentSpace I x) = n := rfl
  let ob := hT.eigenvectorBasis hn
  let basis : Module.Basis (Fin n) Real (TangentSpace I x) := ob.toBasis
  let rho : Fin n → Real := fun i => hT.eigenvalues hn i
  have horth : ∀ i j : Fin n,
      g.inner x (basis i) (basis j) = if i = j then 1 else 0 := by
    intro i j
    have hinner : Inner.inner Real (ob i) (ob j) = D.inner (ob i) (ob j) :=
      DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D (ob i) (ob j)
    change D.inner (ob i) (ob j) = if i = j then 1 else 0
    exact hinner.symm.trans (ob.inner_eq_ite i j)
  have heigen (i : Fin n) :
      ricEndoRaisedFib (I := I) g x (basis i) = rho i • basis i := by
    change T (ob i) = rho i • ob i
    exact hT.apply_eigenvectorBasis hn i
  have hd (i : Fin n) : ricciTensor g x (basis i) (basis i) = rho i := by
    rw [← inner_ricEndoRaisedFib, heigen i, map_smul, smul_apply, horth i i,
      ite_eq_left rfl, smul_eq_mul, mul_one]
  refine ⟨basis, rho, horth, heigen, ?_, ?_⟩
  · intro i
    have nn := h (basis i)
    rw [metricRicciAt_apply_eq_ricciTensor, hd] at nn
    exact nn
  · rw [metricScalarAt_eq_sum_ricciTensor_orthonormal g basis horth]
    exact Finset.sum_congr rfl fun i _ => (hd i).symm

omit [I.Boundaryless] in
theorem RicNonneg.cauchy (h : RicNonneg g x) (v w : TangentSpace I x) :
    (ricciTensor g x v w)^2 ≤ ricciTensor g x v v * ricciTensor g x w w := by
  have q (a : ℝ) : 0 ≤ ricciTensor g x v v * (a*a) + 2 * ricciTensor g x v w * a +
      ricciTensor g x w w := by
    have nn := h (a • v + w)
    rw [metricRicciAt_apply_eq_ricciTensor] at nn
    simp only [map_smul, map_add, add_apply, smul_apply,
      smul_eq_mul, ricciTensor_symm g x w v] at nn
    linarith only [nn]
  have hd := discrim_le_zero q
  unfold discrim at hd
  linarith only [hd]

omit [I.Boundaryless] in
/-- Cauchy–Schwarz for Ricci, summed over the two tensor indices. -/
theorem RicNonneg.sq_le (h : RicNonneg g x) :
    normSq0S g x 2 (metricRicciAt g x) ≤ (metricScalarAt g x)^2 := by
  let ι := Fin (Module.finrank ℝ E)
  let e := smoothOrthoFrameBasis g x
  have he (i j : ι) : g.inner x (e i) (e j) = if i = j then 1 else 0 := by
    simp only [e, smoothOrthoFrameBasis_apply]
    have : NeZero (Module.finrank ℝ E) :=
      ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  let idx : (ι × ι) ≃ (Fin 2 → ι) :=
    ⟨fun p => ![p.1,p.2], fun m => (m 0,m 1), fun _ => rfl,
      fun m => by funext i; fin_cases i <;> rfl⟩
  have eq (p : ι × ι) :
      metricRicciAt g x (fun i => e (idx p i)) = ricciTensor g x (e p.1) (e p.2) := by
    rw [show (fun i => e (idx p i)) = vec2 (I := I) (e p.1) (e p.2) by
      funext i; fin_cases i <;> rfl,metricRicciAt_apply_eq_ricciTensor]
  rw [normSq0S_identity_eq_sum_sq (I := I) g x 2 e
    (metricInverseInBasis_identity_of_orthonormal g e he)]
  simp only [TensorField.Coordinates.component0S_apply]
  rw [← Equiv.sum_comp idx, Fintype.sum_prod_type,metricScalar_eq_scal,
    scalarCurv_eq_orthonormal_trace g x e he,sq (∑ i, ricciTensor g x (e i) (e i)),Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [eq]
  exact h.cauchy _ _

open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.LieDerivative
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open Harnack Harnack.Steady Harnack.Minimum
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
omit [I.Boundaryless] in
theorem RicNonneg.diag (h : RicNonneg g x)
    (u : TangentSpace I x) :
    ricciTensor g x u u ≤ metricScalarAt g x * g.inner x u u := by
  obtain ⟨e,b,he,hb',h0,bs⟩ := h.eigenframe
  have expand (k : TangentSpace I x →ₗ[ℝ] ℝ) :
      k u = ∑ i, g.inner x u (e i) * k (e i) := by
    have t := congrArg k (e.sum_repr u)
    simp only [map_sum,map_smul,smul_eq_mul,Metric.basis_repr_eq_inner_of_orthonormal g e he] at t
    exact t.symm
  have a : ricciTensor g x u u = ∑ i, g.inner x u (e i) * ricciTensor g x u (e i) :=
    expand (ricciTensor g x u).toLinearMap
  have c : g.inner x u u = ∑ i, g.inner x u (e i) * g.inner x u (e i) :=
    expand (g.inner x u).toLinearMap
  rw [a,c,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have d : b i ≤ metricScalarAt g x := bs ▸
    Finset.single_le_sum (s := Finset.univ) (f := b) (fun j _ => h0 j) (Finset.mem_univ i)
  rw [ricciTensor_symm,← inner_ricciSharp,sharp_eq_raised,hb',map_smul,smul_apply,smul_eq_mul,
    g.symm x (e i)]
  nlinarith only [mul_le_mul_of_nonneg_right d (sq_nonneg (g.inner x u (e i)))]

omit [I.Boundaryless] in
theorem RicNonneg.scalar (h : RicNonneg g x) : 0 ≤ metricScalarAt g x := by
  obtain ⟨_,_,_,_,hρ,ht⟩ := h.eigenframe
  rw [← ht]
  exact Finset.sum_nonneg fun i _ => hρ i

end RealPropagation
end AncientKRF
end

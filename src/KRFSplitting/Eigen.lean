import KRFSplitting.RicciNull
import DifferentialGeometry.Geometry.Curvature.CurvatureRicciContraction

/-!
# Ricci eigenframes on a Kähler manifold

The metric fiber construction in ricci_eigenframe adapts the eigenbasis part of
DifferentialGeometry/Geometry/Curvature/CurvatureRicciContraction.lean
(Apache-2.0, see DifferentialGeometry-LICENSE and DifferentialGeometry-NOTICE).
Here the sign follows from BK. A second frame is obtained by J, without a
choice of complex eigenbasis or a simple-spectrum assumption.
-/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 900000

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem inner_ext_at (g : SmoothRiemannianMetric I M) (x : M) {u v : TangentSpace I x}
    (h : ∀ w, g.inner x u w = g.inner x v w) : u = v := by
  by_contra ne
  have pos := g.pos x (u-v) (sub_ne_zero.mpr ne)
  rw [map_sub (g.inner x), sub_apply, h, sub_self] at pos
  exact lt_irrefl _ pos

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
def IsKahler.linearEquiv (hk : IsKahler g J) (x : M) :
    TangentSpace I x ≃ₗ[ℝ] TangentSpace I x :=
  { J x with
    invFun := fun v => -(J x v)
    left_inv := fun v => by simp [hk.square]
    right_inv := fun v => by simp [hk.square] }

theorem IsKahler.ricci_commutes (hk : IsKahler g J) (x : M) (v : TangentSpace I x) :
    ricEndoRaisedFib g x (J x v) = J x (ricEndoRaisedFib g x v) := by
  apply inner_ext_at g x
  intro z
  obtain ⟨w,rfl⟩ := (hk.linearEquiv x).surjective z
  change g.inner x _ (J x w) = g.inner x (J x _) (J x w)
  rw [hk.orthogonal, inner_ricEndoRaisedFib, inner_ricEndoRaisedFib, hk.ricci_J]

theorem IsKahler.ricci_eigenframe (hk : IsKahler g J) (x : M) (hb : BKAt g J x) :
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
    have nn := ricci_nonneg hk x hb (basis i)
    rw [metricRicciAt_apply_eq_ricciTensor, hd] at nn
    exact nn
  · rw [metricScalarAt_eq_sum_ricciTensor_orthonormal g basis horth]
    exact Finset.sum_congr rfl fun i _ => (hd i).symm

end AncientKRF

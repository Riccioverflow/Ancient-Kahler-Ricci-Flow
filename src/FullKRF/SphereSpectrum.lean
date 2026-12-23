import Mathlib.LinearAlgebra.Trace
import FullKRF.RicciTraceBound

/-! # A trace upper bound matching a lower bound on all eigenvalues -/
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
open Symmetry TwoPlanes KahlerIdentities
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open RicciIdentity.Tensor0S
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open TensorNabla
omit [SigmaCompactSpace M]
namespace CurvatureTrace
variable {x : M}
local notation "𝒯" => TangentSpace (𝓡 n) x
local notation "ℛ" => riemannOp (metricCov G) x


omit [T2Space M] in
theorem spectrum_scalar (A : Module.End ℝ 𝒯) (hs : ∀ y z, G.inner x (A y) z = G.inner x y (A z))
    (c : ℝ) (ht : LinearMap.trace ℝ _ A ≤ (n:ℝ)*c)
    (h : ∀ e : Module.Basis (Fin n) ℝ 𝒯,
      (∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0) →
      ∀ i : Fin n, ∀ d : ℝ, A (e i) = d • e i → c ≤ d) :
    ∀ w, A w = c • w := by
  classical
  let D := (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := 𝓡 n) G x).metric
  let : InnerProductSpace.Core Real (𝒯) := D.toCore
  let : NormedAddCommGroup (𝒯) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (𝒯) _ _ _
      D.toCore
  let : InnerProductSpace Real (𝒯) :=
    @InnerProductSpace.ofCore Real (𝒯) _ _ _ D.toCore.toCore
  have hA : A.IsSymmetric := by
    intro y z
    rw [Metric.MetricFiberData.toCore_inner D (A y) z,
      Metric.MetricFiberData.toCore_inner D y (A z)]
    exact hs y z
  have hn : Module.finrank ℝ 𝒯 = n := finrank_euclideanSpace_fin
  let ob := hA.eigenvectorBasis hn
  let e : Module.Basis (Fin n) ℝ 𝒯 := ob.toBasis
  let ρ := hA.eigenvalues hn
  let B := (G.inner x).toBilinForm
  have he (i j : Fin n) : B (e i) (e j) = if i = j then 1 else 0 := by
    have hi : Inner.inner ℝ (ob i) (ob j) = D.inner (ob i) (ob j) :=
      Metric.MetricFiberData.toCore_inner D (ob i) (ob j)
    exact hi.symm.trans (ob.inner_eq_ite i j)
  have hf (i : Fin n) : A (e i) = ρ i • e i := hA.apply_eigenvectorBasis hn i
  have hl (i : Fin n) : c ≤ ρ i := h e he i _ (hf i)
  have htr : LinearMap.trace ℝ _ A = ∑ i, ρ i := by
    rw [LinearMap.trace_eq_matrix_trace ℝ e,Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,hf,map_smul,
      Module.Basis.repr_self,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]
  have heq (i : Fin n) : ρ i = c := by
    by_contra hn'
    have hi := lt_of_le_of_ne (hl i) (Ne.symm hn')
    have hh := Finset.sum_lt_sum (s := Finset.univ) (f := fun _ : Fin n => c) (g := ρ)
      (fun j _ => hl j) ⟨i,Finset.mem_univ _,hi⟩
    rw [← htr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    exact ht.not_gt hh
  have ha : A = c • LinearMap.id := by
    apply e.ext
    intro i
    rw [hf,heq]
    rfl
  intro w
  rw [ha]
  rfl

end CurvatureTrace

end Paper
end AncientKRF
end

import KRFRank.FormBochner
import KRFRank.FormRange
import KRFRank.HermitianContraction
import KRFRank.RicciComponents

/-! # Orthonormal eigenvectors for a Hermitian tensor
The construction uses the metric fiber argument from KRFSplitting.Eigen.
-/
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
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology
local notation "TF" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)


open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
local notation "Fn" => C^∞⟮I,M;ℝ⟯


variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2} {c d : ℝ}

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {ρ : Fin (Module.finrank ℝ E) → ℝ}

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem form_raise (g : SmoothRiemannianMetric I M) (B : TF 2) (x : M) :
    ∃ T : TangentSpace I x →ₗ[ℝ] TangentSpace I x,
      ∀ v w, g.inner x (T v) w = B x (vec2 v w) := by
  obtain ⟨b,hb⟩ := exists_orthonormal_basis g x
  let T : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    { toFun := fun v => ∑ i, formAt B x v (b i) • b i
      map_add' := by intro u v; simp only [map_add,LinearMap.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := by
        intro r v
        simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply] }
  refine ⟨T,fun v w => ?_⟩
  change g.inner x (∑ i, formAt B x v (b i) • b i) w = formAt B x v w
  conv_rhs => rw [← orth_coordinates b hb w]
  simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem form_spectrum (g : SmoothRiemannianMetric I M)
    (hs : ∀ a b, B x (vec2 a b) = B x (vec2 b a)) :
    ∃ (e : Module.Basis (Fin Rk) ℝ (TangentSpace I x)) (ρ : Fin Rk → ℝ),
      (∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) ∧
      ∀ i z, B x (vec2 (e i) z) = ρ i * g.inner x (e i) z := by
  classical
  obtain ⟨T,ht⟩ := form_raise g B x
  let D := (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ _ _ D.toCore
  let : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  have hT : T.IsSymmetric := by
    intro u v
    rw [DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D (T u) v,
      DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D u (T v)]
    change g.inner x (T u) v = g.inner x u (T v)
    rw [ht,g.symm x u,ht,hs]
  have hn : Module.finrank Real (TangentSpace I x) = Rk := rfl
  let ob := hT.eigenvectorBasis hn
  refine ⟨ob.toBasis,hT.eigenvalues hn,?_,?_⟩
  · intro i j
    have hinner : Inner.inner Real (ob i) (ob j) = D.inner (ob i) (ob j) :=
      DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D (ob i) (ob j)
    exact hinner.symm.trans (ob.inner_eq_ite i j)
  intro i z
  have he : T (ob.toBasis i) = hT.eigenvalues hn i • ob.toBasis i := hT.apply_eigenvectorBasis hn i
  rw [← ht,he,map_smul,smul_apply,smul_eq_mul]

omit [BoundarylessManifold I M] [CompleteSpace E] [I.Boundaryless] [T2Space M] in
theorem form_rotate_eigen (hk : IsKahler g J)
    (hj : ∀ a b, B x (vec2 (J x a) (J x b)) = B x (vec2 a b))
    (he : ∀ z, B x (vec2 u z) = c * g.inner x u z) (z : TangentSpace I x) :
    B x (vec2 (J x u) z) = c * g.inner x (J x u) z := by
  obtain ⟨w,rfl⟩ := (hk.linearEquiv x).surjective z
  change B x (vec2 (J x u) (J x w)) = c * g.inner x (J x u) (J x w)
  rw [hj,hk.orthogonal,he]

end AncientKRF.TwoPlanes
end

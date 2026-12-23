import FullKRF.PicComparisonField
import FullKRF.EinsteinEntries
import FullKRF.PicBlockGerm

/-! # Smooth components of the representative in a radial moving frame -/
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

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

open CurvatureTrace Continuation
open DifferentialGeometry.Geometry.Metric
namespace Jacobi
local notation "EndX" => Tx →L[ℝ] Tx
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "FEnd" => Eₙ →L[ℝ] Eₙ
variable {y z₀ : M} {P Q : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x}
    {A : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) y}
    {S : Set M} {X : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → SmoothField (𝓡 n) M}
    {L : ∀ y : M, TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y}

open Rigidity Einstein
namespace Comparison
variable {D : ∀ x : M, Rigidity.Operator (TangentSpace (𝓡 n) x)}

omit [SigmaCompactSpace M]

omit [T2Space M] in
theorem Coherent.carry (hd : Coherent G D)
    (ha : Transport G (p := x) (q := y) A) (u v w : Tx) :
    D y (A u) (A v) (A w) = A (D x u v w) := by
  rw [← hd ha,back_apply,LinearEquiv.apply_symm_apply]

omit [T2Space M] in
theorem Coherent.entry (hd : Coherent G D) (hp : ParallelNull G)
    (ha : Transport G (p := x) (q := y) A) (u v w z : Tx) :
    G.inner y (D y (A u) (A v) (A w)) (A z) = G.inner x (D x u v w) z := by
  rw [hd.carry ha,(ha.preserves hp).metric]

open DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup TensorField.tangentSpaceNormedSpace

variable [T2Space (TangentBundle (𝓡 n) M)]

theorem Coherent.smooth (hd : Coherent G D) (hp : ParallelNull G)
    (U V W Z : SmoothField Iₙ M) : ContMDiff Iₙ Iᵣ ∞
      (fun y => G.inner y (D y (U y) (V y) (W y)) (Z y)) := by
  intro x
  obtain ⟨e,he⟩ := exists_orthonormal_basis G x
  obtain ⟨_,Y,_,_,hY⟩ := exists_localized_radial_transport_sections G x e
  let C (i j k l) := G.inner x (D x (e i) (e j) (e k)) (e l)
  have hh : ContMDiff Iₙ Iᵣ ∞ (fun y => ∑ l, ∑ k, ∑ j, ∑ i,
      G.inner y (Y l y) (Z y) * (G.inner y (Y k y) (W y) *
      (G.inner y (Y j y) (V y) * (G.inner y (Y i y) (U y) * C i j k l)))) := by
    apply contMDiff_finsetSum
    intro l _
    apply contMDiff_finsetSum
    intro k _
    apply contMDiff_finsetSum
    intro j _
    apply contMDiff_finsetSum
    intro i _
    exact (Metric.contMDiff_metric_inner G (Y l) Z).mul
      ((Metric.contMDiff_metric_inner G (Y k) W).mul
        ((Metric.contMDiff_metric_inner G (Y j) V).mul
          ((Metric.contMDiff_metric_inner G (Y i) U).mul contMDiff_const)))
  refine (hh x).congr_of_eventuallyEq ?_
  filter_upwards [hY,radial_transport G x] with y hy hA
  obtain ⟨A,hA,h₁⟩ := hA
  have h₂ (i) : Y i y = A (e i) := (hy i).trans (h₁ _).symm
  have h₃ (i j) : G.inner y ((e.map A) i) ((e.map A) j) = if i = j then 1 else 0 :=
    ((hA.preserves hp).metric _ _).trans (he _ _)
  refine (Einstein.expansion (B := (G.inner y).toBilinForm) (e.map A) h₃ (D y) (U y) (V y)
    (W y) (Z y)).trans ?_
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [h₂]
  unfold C
  rw [← hd.entry hp hA (e i) (e j) (e k) (e l)]
  rfl

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end

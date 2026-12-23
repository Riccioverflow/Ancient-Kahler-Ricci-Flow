import FullKRF.FiniteFrames
import FullKRF.RealTensor

/-! # Every normalized real compact factor admits one of finitely many tangent identifications -/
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

open Symmetry CurvatureTrace Rigidity
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
omit [SigmaCompactSpace M]

local notation "En" => EuclideanSpace ℝ (Fin n)

theorem RealFactor.frames (n : ℕ) (p : ∀ A : RealFactor.{u} n, A.X) :
    ∃ w : Finset (RealFactor.{u} n), ∀ A : RealFactor.{u} n, ∃ D ∈ w,
      ∃ U : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
        (∀ x y, D.g.inner (p D) (U x) (U y) = A.g.inner (p A) x y) ∧
        ∀ x y z, Symmetry.radial D.g (p D) (U x) (U y) (U z) =
          Symmetry.radial A.g (p A) x y z := by
  let E := EuclideanSpace ℝ (Fin n)
  let C (A : RealFactor.{u} n) := metricForm A.g (p A)
  let S (A : RealFactor.{u} n) : Operator E := operator A.g (p A)
  have he (A : RealFactor.{u} n) : ∃ f : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      ∀ i j, C A (f i) (f j) = if i = j then 1 else 0 :=
    Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis A.g (p A)
  obtain ⟨w,hw⟩ := finite_frames (c := 1/2) (by norm_num) C S
    (fun A => metricForm_symm A.g (p A)) (fun A => A.g.pos (p A)) he
    (fun A => A.tensor (p A))
  refine ⟨w,fun A => ?_⟩
  obtain ⟨D,hd,L,hL,hR⟩ := hw A
  refine ⟨D,hd,L.toContinuousLinearEquiv,hL,?_⟩
  intro x y z
  change C D (L x) (S D (L y) (L z) (L z)) = C A x (S A y z z)
  rw [← hR,hL]

end Paper
end AncientKRF
end

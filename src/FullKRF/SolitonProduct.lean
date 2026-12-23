import FullKRF.SolitonAverage
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models

/-! # Gaussian potential on a product with any Einstein manifold -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

namespace AncientKRF
namespace Paper
namespace Potential
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [T2Space X] {g : SmoothRiemannianMetric I X} {c : ℝ}

variable {m : ℕ}
local notation "Zm" => EuclideanSpace ℝ (Fin m)

theorem einstein (he : ∀ x v w, ricciTensor g x v w = c * g.inner x v w) :
    gradientRicciSoliton g 0 (2*c) := by
  intro x v w
  change ricciTensor g x v w + hessFun g (fun _ => (0:ℝ)) x v w = _
  rw [he,zero_hessian]
  change c * g.inner x v w + 0 = _
  ring

theorem euclidean (m : ℕ) (c : ℝ) :
    gradientRicciSoliton (euclideanMetric (E := EuclideanSpace ℝ (Fin m)))
      ((2*c) • gaussianPotential) (2*c) := by
  intro x v w
  let f := gaussianPotential (E := EuclideanSpace ℝ (Fin m))
  change ricciTensor _ x v w + hessFun _ ((2*c) • (f : _ → ℝ)) x v w = _
  rw [euclideanMetric_ricciTensor,hessFun_smul]
  change 0 + 2*c * hessFun (euclideanMetric (E := EuclideanSpace ℝ (Fin m))) f x v w = _
  rw [gaussianPotential_hessian]
  ring

theorem product (he : ∀ x v w, ricciTensor g x v w = c * g.inner x v w) :
    ∃ u : C^∞⟮I.prod (𝓡 m),X × Zm;ℝ⟯,
      gradientRicciSoliton (g.prod (euclideanMetric (E := Zm))) u (2*c) ∧
      ∀ z, u z = c/2 * ‖z.2‖^2 := by
  refine ⟨_,gradientRicciSoliton_prod (einstein he) (euclidean m c),?_⟩
  intro z
  change (0:ℝ) + 2*c * (‖z.2‖^2/4) = _
  ring

end Potential

end Paper
end AncientKRF
end

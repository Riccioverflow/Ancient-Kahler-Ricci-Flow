import FullKRF.AlongDerivative

/-! # The chain rule for the covariant derivative along a parametrized map -/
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
namespace FormPower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  {f : Y → M}
  {v w : ∀ z, TangentSpace (𝓡 n) (f z)}
omit [SigmaCompactSpace M]

variable {p : Y}
attribute [local instance] localTwo localOne


variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H' Z] {g : Z → Y} {z : Z}

omit [T2Space M] in
theorem Along.chain (hv : Along (n := n) I f v) (G : SmoothRiemannianMetric (𝓡 n) M)
    (hg : ContMDiff I' I ∞ g) (b : TangentSpace I' z) :
    alongD G I' (f ∘ g) (fun q => v (g q)) z b =
      alongD G I f v (g z) (mfderiv I' I g z b) := by
  let L := fun y => (⟨f y,v y⟩ : TangentBundle (𝓡 n) M)
  have hl : MDifferentiableAt I (𝓡 n).tangent L (g z) :=
    ContMDiff.mdifferentiable hv (by simp) _
  change (leviCivitaConnection G).connector (L (g z)) (mfderiv I' (𝓡 n).tangent (L ∘ g) z b) = _
  rw [mfderiv_comp z hl (hg.mdifferentiable (by simp) z)]
  rfl

end FormPower

end Paper
end AncientKRF
end

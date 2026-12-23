import FullKRF.PushDerivative

/-! # Symmetry of the mixed derivative on commuting pairs of fields -/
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


open DifferentialGeometry.Geometry.Operator
variable [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ Y] [BoundarylessManifold I Y] [T2Space Y]

theorem scalar_second (g : SmoothRiemannianMetric I Y) (X : SmoothField I Y)
    {φ : Y → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (a : TangentSpace I p) :
    mvfderiv I (fun z => mvfderiv I φ z (X z)) p a =
      hessFun g φ p a (X p) +
        g.inner p (gradientFun g φ p) (leviCivitaConnection g X p a) := by
  have he : (fun z => mvfderiv I φ z (X z)) = fun z => g.inner z (gradientFun g φ z) (X z) :=
    funext fun z => (inner_gradientFun g φ z _).symm
  rw [he,hessFun_eq_cov_grad g hφ]
  exact (leviCivitaConnection_isMetricCompatible g).mvfderiv_inner a
    ((gradientFun_smooth g hφ).mdifferentiable (by simp) p)
    (X.contMDiff.mdifferentiable (by simp) p)

theorem push_symm (g : SmoothRiemannianMetric I Y) (G : SmoothRiemannianMetric (𝓡 n) M)
    (hf : ContMDiff I (𝓡 n) ∞ f) (X Z : SmoothField I Y)
    (h : leviCivitaConnection g X p (Z p) = leviCivitaConnection g Z p (X p)) :
    alongD G I f (push (n := n) I f X) p (Z p) =
      alongD G I f (push (n := n) I f Z) p (X p) := by
  apply push_symm_of_commute G hf X Z
  intro φ hφ
  rw [scalar_second g X hφ,scalar_second g Z hφ,hessFun_symm_of_boundaryless g hφ p (Z p) (X p),h]

end FormPower

end Paper
end AncientKRF
end

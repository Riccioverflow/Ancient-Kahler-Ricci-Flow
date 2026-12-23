import FullKRF.GradientTest

/-! # Testing the derivative of a pushforward with scalar functions -/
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
variable [IsManifold I ∞ Y]

def push (I : ModelWithCorners ℝ E H) [IsManifold I ∞ Y] (f : Y → M) (X : SmoothField I Y) (z : Y) :
    TangentSpace (𝓡 n) (f z) :=
  mfderiv I (𝓡 n) f z (X z)

omit [T2Space M] in
theorem push_along (hf : ContMDiff I (𝓡 n) ∞ f) (X : SmoothField I Y) :
    Along (n := n) I f (push (n := n) I f X) :=
  (hf.contMDiff_tangentMap (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))).comp X.contMDiff

omit [T2Space M] in
theorem test_push (G : SmoothRiemannianMetric (𝓡 n) M) (hf : ContMDiff I (𝓡 n) ∞ f)
    (X : SmoothField I Y) (a : TangentSpace I p) {φ : M → ℝ}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ) :
    mvfderiv I (fun z => mvfderiv I (φ ∘ f) z (X z)) p a =
      G.inner (f p) (leviCivitaConnection G (gradientFun G φ) (f p)
        (mfderiv I (𝓡 n) f p a)) (push (n := n) I f X p) +
      G.inner (f p) (gradientFun G φ (f p)) (alongD G I f (push (n := n) I f X) p a) := by
  let Z : SmoothField (𝓡 n) M := ⟨gradientFun G φ,gradientFun_smooth G hφ⟩
  have he : (fun z => mvfderiv I (φ ∘ f) z (X z)) =
      fun z => G.inner (f z) (Z (f z)) (push (n := n) I f X z) := by
    funext z
    rw [show Z (f z) = gradientFun G φ (f z) from rfl,inner_gradientFun]
    exact mvfderiv_comp_apply z (hφ.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _) _
  rw [he,(along_section hf Z).deriv_inner (push_along hf X) G a,alongD_section G hf Z]
  rfl

theorem push_symm_of_commute (G : SmoothRiemannianMetric (𝓡 n) M)
    (hf : ContMDiff I (𝓡 n) ∞ f) (X Z : SmoothField I Y)
    (hc : ∀ φ : Y → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ →
      mvfderiv I (fun z => mvfderiv I φ z (X z)) p (Z p) =
      mvfderiv I (fun z => mvfderiv I φ z (Z z)) p (X p)) :
    alongD G I f (push (n := n) I f X) p (Z p) =
      alongD G I f (push (n := n) I f Z) p (X p) := by
  apply metric_test G
  intro w
  obtain ⟨φ,hφ,hw⟩ := prescribed_gradient G w
  rw [← hw,G.symm,G.symm (f p) (alongD G I f (push (n := n) I f Z) p (X p))]
  have he := hc _ (hφ.comp hf)
  rw [test_push G hf X (Z p) hφ,test_push G hf Z (X p) hφ] at he
  have h := grad_cov_symm G hφ (x := f p) (push (n := n) I f Z p) (push (n := n) I f X p)
  unfold push at h he
  rw [h] at he
  exact add_left_cancel he

end FormPower

end Paper
end AncientKRF
end

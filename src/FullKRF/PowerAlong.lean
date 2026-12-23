import FullKRF.ParallelAlong
import FullKRF.PowerPolynomial

/-! # Differentiating Kähler powers along a smooth map -/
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


variable {l : ℕ} {u : Slot l → ∀ z, TangentSpace (𝓡 n) (f z)}

theorem smooth_power_along (hu : ∀ i, Along (n := n) I f (u i))
    (k : IsKahler G J) (hf : ContMDiff I (𝓡 n) ∞ f) :
    ContMDiff I 𝓘(ℝ) ∞ (fun z => power (form G J (f z)) l (fun i => u i z)) := by
  let A := fun z i j => form G J (f z) (u i z) (u j z)
  have hs (i j) : ContMDiff I 𝓘(ℝ) ∞ (fun z => A z i j) := (hu i).form_smooth (hu j) k hf
  exact (polynomial_smooth (A := A) hs).congr (fun _ => (polynomial_eq _ _).symm)

theorem deriv_power_along (hu : ∀ i, Along (n := n) I f (u i))
    (k : IsKahler G J) (hf : ContMDiff I (𝓡 n) ∞ f) (a : TangentSpace I p) :
    mvfderiv I (fun z => power (form G J (f z)) l (fun i => u i z)) p a =
      variation (power (form G J (f p)) l) (fun i => u i p)
        (fun i => alongD G I f (u i) p a) := by
  let A := fun z i j => form G J (f z) (u i z) (u j z)
  have hs (i j) : ContMDiff I 𝓘(ℝ) ∞ (fun z => A z i j) := (hu i).form_smooth (hu j) k hf
  have he : (fun z => power (form G J (f z)) l (fun i => u i z)) = fun z => polynomial (A z) :=
    funext fun _ => (polynomial_eq _ _).symm
  rw [he,polynomial_deriv (A := A) hs,power_variation]
  have hd : (fun i j => mvfderiv I (fun z => A z i j) p a) =
      fun i j => form G J (f p) (alongD G I f (u i) p a) (u j p) +
        form G J (f p) (u i p) (alongD G I f (u j) p a) :=
    funext fun i => funext fun j => (hu i).deriv_form (hu j) k hf a
  rw [hd]

end FormPower

end Paper
end AncientKRF
end

import FullKRF.MovingForm
import FullKRF.TimeIntegral

/-! # The time derivative of the pullback density equals the divergence of the flux -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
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

variable {d l : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 d) N}
    {K : TangentJ (𝓡 d) N} {f : M → N}
omit [SigmaCompactSpace M]
attribute [local instance] localTwo localOne
variable {w : ∀ z, TangentSpace (𝓡 d) (f z)} {x : M}
open Function

open DifferentialGeometry.Geometry.VectorField
variable {A : ℝ × M → N}


open DifferentialGeometry.Analysis.Integration.DivergenceTheorem

theorem profile_time (k : IsKahler G J) (hd : 2*l = n) (h : IsKahler H K)
    (hA : ContMDiff ((𝓘(ℝ)).prod (𝓡 n)) (𝓡 d) ∞ A) (t : ℝ) (x : M) :
    mvfderiv ((𝓘(ℝ)).prod (𝓡 n)) (profile k hd H K A) (t,x) (timeAxis n M (t,x)) =
      Local.Formula.divergenceG G
        (fluxField k hd h (slice_smooth hA t) (velocity_along hA t)) x := by
  obtain ⟨U,_,hv,hU⟩ := normal_frame k hd x
  have he : (fun s => frameValue U H K A (s,x)) = fun s => profile k hd H K A (s,x) := by
    funext s
    rw [frame_profile U k hd H K hA (s,x),hv,mul_one]
  have ha := real_time_deriv (frameValue_smooth U h hA) t x
  rw [he] at ha
  refine ((real_time_deriv (profile_smooth k hd h hA) t x).unique ha).trans ?_
  refine (deriv_power_along (u := fun i => push (n := d) ((𝓘(ℝ)).prod (𝓡 n)) A (spaceAxis (U i)))
    (fun i => push_along hA (spaceAxis (U i))) h hA (timeAxis n M (t,x))).trans ?_
  rw [div_variation k hd h (slice_smooth hA t) (velocity_along hA t) U hv hU]
  congr 1
  · exact funext fun i => (push_slice hA (U i) t x).symm
  · exact funext fun i => deriv_velocity G H hA (U i) t x

end FormPower

end Paper
end AncientKRF
end

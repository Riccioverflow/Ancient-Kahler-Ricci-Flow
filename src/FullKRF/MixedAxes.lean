import FullKRF.TimeFields
import FullKRF.AlongChain

/-! # Exchanging the space and parameter derivatives of a smooth map -/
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


theorem time_commute (G : SmoothRiemannianMetric (𝓡 n) M)
    (X : SmoothField (𝓡 n) M) (p : ℝ × M) :
    leviCivitaConnection (euclideanMetric.prod G) (spaceAxis X) p (timeAxis n M p) =
    leviCivitaConnection (euclideanMetric.prod G) (timeAxis n M) p (spaceAxis X p) := by
  unfold spaceAxis timeAxis
  rw [leviCivita_productVectorField_apply,leviCivita_productVectorField_apply]
  simp [(leviCivitaConnection G).isCovariantDerivativeOnUniv.zero,
    (leviCivitaConnection (euclideanMetric (E := ℝ))).isCovariantDerivativeOnUniv.zero]

theorem deriv_velocity (G : SmoothRiemannianMetric (𝓡 n) M)
    (H : SmoothRiemannianMetric (𝓡 d) N) (hA : ContMDiff ((𝓘(ℝ)).prod (𝓡 n)) (𝓡 d) ∞ A)
    (X : SmoothField (𝓡 n) M) (t : ℝ) (x : M) :
    alongD H ((𝓘(ℝ)).prod (𝓡 n)) A (push (n := d) ((𝓘(ℝ)).prod (𝓡 n)) A (spaceAxis X)) (t,x) (timeAxis n M (t,x)) =
    alongD H (𝓡 n) (fun z => A (t,z)) (velocity (d := d) n A t) x (X x) := by
  have hs : ContMDiff (𝓡 n) ((𝓘(ℝ)).prod (𝓡 n)) ∞ (fun z : M => (t,z)) := contMDiff_const.prodMk contMDiff_id
  have he := (push_along hA (timeAxis n M)).chain H hs (X x)
  rw [mfderiv_prod_right] at he
  exact (push_symm (euclideanMetric.prod G) H hA (spaceAxis X) (timeAxis n M)
    (time_commute G X (t,x))).trans he.symm

end FormPower

end Paper
end AncientKRF
end

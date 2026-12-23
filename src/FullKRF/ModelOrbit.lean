import FullKRF.ModelCentered
import FullKRF.ModelDescent

/-! # The metric quotient depends only on the conjugacy class of the image -/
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
universe u v
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}
omit [T2Space M] [SigmaCompactSpace M]
open Conjugacy
attribute [local instance] RealPresentation.finite
variable {k m j : ℕ} {A : RealFactor.{u} k}


namespace RealPresentation
variable (P : RealPresentation G)

theorem orbit_projection (ρ : P.Γ →* A.rotations P.m)
    (T : A.total P.m ≃ P.N.total P.m)
    (hT : ∀ x y, riemannianEDistOf (P.N.bar P.m) (T x) (T y) =
      riemannianEDistOf (A.bar P.m) x y)
    (he : ∀ a z, T (A.rotate (ρ a) z) = a • T z)
    {S : Set (A.rotations P.m)} (hs : Related (range ρ) S) :
    ∃ pr : A.total P.m → M, ModelProjection S G pr := by
  obtain ⟨c,hc⟩ := hs
  let U := (A.rotate c).trans T
  have hu (x y : A.total P.m) : riemannianEDistOf (P.N.bar P.m) (U x) (U y) =
      riemannianEDistOf (A.bar P.m) x y :=
    (hT _ _).trans (A.rotate_distance _ _ _)
  refine ⟨P.projection ∘ U,P.surj.comp U.surjective,?_,?_,?_⟩
  · intro x y
    rw [Function.comp_apply,Function.comp_apply,P.proj_eq]
    constructor
    · rintro ⟨a,ha⟩
      refine ⟨_,(hc _).mp (mem_range_self a),?_⟩
      change a • T (A.rotate c y) = T (A.rotate c x) at ha
      rw [← he] at ha
      rw [A.rotate_mul,A.rotate_mul,A.rotate_inv,T.injective ha,Equiv.symm_apply_apply]
    rintro ⟨d,hd,rfl⟩
    have hm : c * d * c⁻¹ ∈ range ρ := (hc _).mpr (by
      rw [← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,mul_assoc,inv_mul_cancel,mul_one]
      exact hd)
    obtain ⟨a,ha⟩ := hm
    refine ⟨a,?_⟩
    change a • T (A.rotate c y) = T (A.rotate c (A.rotate d y))
    rw [← he,ha,A.rotate_mul,A.rotate_mul,A.rotate_inv,Equiv.symm_apply_apply]
  · exact fun x y => (P.projection_le (U x) (U y)).trans_eq (hu x y)
  intro x y r hr
  apply le_edistOf_of_coveringMap_localPullMetric _ _ P.localD P.cover P.pull
  intro z hz
  obtain ⟨w,rfl⟩ := U.surjective z
  rw [hu]
  exact hr w hz

theorem action_class (h : P.N.Isometric A) :
    ∃ ρ : P.Γ →* A.rotations P.m, ∀ S, Related (range ρ) S →
      ∃ pr : A.total P.m → M, ModelProjection S G pr := by
  obtain ⟨ρ,T,hT,he⟩ := P.centered h
  exact ⟨ρ,fun _ hs => P.orbit_projection ρ T hT he hs⟩

end RealPresentation

end Paper
end AncientKRF
end

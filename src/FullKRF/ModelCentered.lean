import FullKRF.ModelPythagoras
import FullKRF.FiniteMean
import FullKRF.EuclideanDeck
import FullKRF.FactorIsometry

/-! # Center the Euclidean action and transport the compact action to an isometric factor -/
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

theorem transported_action (e : P.N.X ≃ A.X)
    (he : ∀ x y, riemannianEDistOf A.g (e x) (e y) = riemannianEDistOf P.N.g x y) :
    ∃ ρ : P.Γ →* A.compactGroup,
      ∀ a x, ρ a x = e (P.compactAction a (e.symm x)) := by
  let := inducedMetricSpace A.g
  let f (a : P.Γ) : A.X ≃ A.X :=
    (e.symm.trans (P.compactAction a).toEquiv).trans e
  have hf (a : P.Γ) : Isometry (f a) := by
    intro x y
    change riemannianEDistOf A.g (e (P.compactAction a (e.symm x)))
      (e (P.compactAction a (e.symm y))) = riemannianEDistOf A.g x y
    have h := riemannianEDistOf_pullbackMetricCross P.N.g (P.compactAction a)
      (e.symm x) (e.symm y)
    rw [P.compact_isometry] at h
    rw [he,← h,← he,e.apply_symm_apply,e.apply_symm_apply]
  refine ⟨{toFun := fun a => ⟨f a,hf a⟩, map_one' := ?_,map_mul' := ?_},fun _ _ => rfl⟩
  · apply IsometryEquiv.ext
    intro x
    have hh := P.deck_apply 1 (e.symm x,0)
    rw [one_smul] at hh
    exact (congrArg e (congrArg Prod.fst hh.symm)).trans (e.apply_symm_apply x)
  intro a b
  apply IsometryEquiv.ext
  intro x
  have hh := P.deck_apply (a*b) (e.symm x,0)
  rw [mul_smul,P.deck_apply b,P.deck_apply a] at hh
  change e (P.compactAction (a*b) (e.symm x)) =
    e (P.compactAction a (e.symm (e (P.compactAction b (e.symm x)))))
  rw [e.symm_apply_apply]
  exact congrArg e (congrArg Prod.fst hh.symm)

theorem centered (h : P.N.Isometric A) :
    ∃ (ρ : P.Γ →* A.rotations P.m) (T : A.total P.m ≃ P.N.total P.m),
      (∀ x y, riemannianEDistOf (P.N.bar P.m) (T x) (T y) =
        riemannianEDistOf (A.bar P.m) x y) ∧
      ∀ a z, T (A.rotate (ρ a) z) = a • T z := by
  obtain ⟨e,he⟩ := h
  obtain ⟨L,hL⟩ := P.transported_action e he
  obtain ⟨p,σ,hσ⟩ := Atlas.orthogonal P.baseAction
  let T : A.total P.m ≃ P.N.total P.m := e.symm.prodCongr (Equiv.addRight p)
  refine ⟨L.prod σ,T,?_,?_⟩
  · apply A.bar_distance P.N (T := T)
    · intro x y
      change riemannianEDistOf P.N.g (e.symm x.1) (e.symm y.1) = _
      rw [← he,e.apply_symm_apply,e.apply_symm_apply]
    · intro x y
      exact dist_add_right x.2 y.2 p
  intro a z
  rw [P.deck_apply]
  change (e.symm (L a z.1),σ a z.2 + p) =
    (P.compactAction a (e.symm z.1),P.baseAction a (z.2+p))
  rw [hL,e.symm_apply_apply,hσ]

end RealPresentation

end Paper
end AncientKRF
end

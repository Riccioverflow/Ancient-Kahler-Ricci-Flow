import FullKRF.RealModuli
import KRFCover.Average

/-! # The two component actions on a normalized real model -/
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

namespace RealPresentation
omit [SigmaCompactSpace M] [T2Space M]
variable (P : RealPresentation G)

abbrev V := EuclideanSpace ℝ (Fin P.m)
abbrev Γ := coveringDeckGroup P.projection

theorem split_deck (a : P.Γ) :
    ∃ (φ : P.N.X ≃ₘ⟮𝓡 P.k,𝓡 P.k⟯ P.N.X) (f : P.V ≃ᵢ P.V),
      pullbackMetricCross P.N.g φ = P.N.g ∧
      ∀ z : P.N.total P.m, a • z = (φ z.1, f z.2) := by
  have hr (x : P.N.X) (v : TangentSpace (𝓡 P.k) x) (hv : v ≠ 0) :
      0 < ricciTensor P.N.g x v v := by
    rw [P.N.einstein]
    exact mul_pos (by norm_num) (P.N.g.pos x v hv)
  obtain ⟨φ,ψ,he,hφ,hψ⟩ := Cover.split_isometry hr (P.isometry a)
  have hi : Isometry ψ := by
    intro x y
    have h := Metric.Pullback.Diffeomorph.pullbackMetric_edist
      (euclideanMetric (E := P.V)) ψ x y
    rw [Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric] at hψ
    rw [hψ,riemannianEDistOf_euclideanMetric,riemannianEDistOf_euclideanMetric] at h
    exact h.symm
  refine ⟨φ,⟨ψ.toEquiv,hi⟩,hφ,?_⟩
  intro z
  change coveringDeckGroupDiffeomorph P.localD a z = _
  rw [he]
  rfl

def compactAction (a : P.Γ) : P.N.X ≃ₘ⟮𝓡 P.k,𝓡 P.k⟯ P.N.X := (P.split_deck a).choose

def baseMap (a : P.Γ) : P.V ≃ᵢ P.V := (P.split_deck a).choose_spec.choose

theorem compact_isometry (a : P.Γ) :
    pullbackMetricCross P.N.g (P.compactAction a) = P.N.g :=
  (P.split_deck a).choose_spec.choose_spec.1

theorem deck_apply (a : P.Γ) (z : P.N.total P.m) :
    a • z = (P.compactAction a z.1, P.baseMap a z.2) :=
  (P.split_deck a).choose_spec.choose_spec.2 z

def baseAction : P.Γ →* (P.V ≃ᵢ P.V) where
  toFun := P.baseMap
  map_one' := by
    ext v : 1
    obtain ⟨x⟩ := (inferInstance : Nonempty P.N.X)
    have he := P.deck_apply 1 (x,v)
    rw [one_smul] at he
    exact congrArg Prod.snd he.symm
  map_mul' a b := by
    ext v : 1
    obtain ⟨x⟩ := (inferInstance : Nonempty P.N.X)
    have he := P.deck_apply (a*b) (x,v)
    rw [mul_smul,P.deck_apply b,P.deck_apply a] at he
    exact congrArg Prod.snd he.symm

theorem base_apply (a : P.Γ) (z : P.N.total P.m) : (a • z).2 = P.baseAction a z.2 :=
  congrArg Prod.snd (P.deck_apply a z)

end RealPresentation

end Paper
end AncientKRF
end

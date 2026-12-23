import FullKRF.EuclideanDeck
import FullKRF.FiniteOrbit

/-! # The projection of a real model to its Euclidean orbifold -/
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
omit [T2Space M] [SigmaCompactSpace M]
attribute [local instance] RealPresentation.finite
variable (P : RealPresentation G)

abbrev Base := Atlas.Base P.baseAction
abbrev pr := Atlas.pr P.baseAction

def bundleMap (x : M) : P.Base := P.pr (P.surj x).choose.2

theorem proj_eq (x y : P.N.total P.m) :
    P.projection x = P.projection y ↔ ∃ a : P.Γ, a • y = x :=
  P.quotient_map.apply_eq_iff_mem_orbit

theorem commutes (z : P.N.total P.m) : P.bundleMap (P.projection z) = P.pr z.2 := by
  unfold bundleMap
  apply (Atlas.pr_eq P.baseAction).mpr
  obtain ⟨a,ha⟩ := (P.proj_eq _ z).mp (P.surj (P.projection z)).choose_spec
  exact ⟨a,(P.base_apply a z).symm.trans (congrArg Prod.snd ha)⟩

theorem bundleMap_surj : Function.Surjective P.bundleMap := by
  intro q
  obtain ⟨y,rfl⟩ := Atlas.pr_surj P.baseAction q
  obtain ⟨x⟩ := (inferInstance : Nonempty P.N.X)
  exact ⟨P.projection (x,y),P.commutes _⟩

theorem bundleMap_continuous : Continuous P.bundleMap := by
  have he : P.bundleMap ∘ P.projection = P.pr ∘ Prod.snd := funext P.commutes
  rw [P.quotient_map.toIsQuotientMap.continuous_iff,he]
  exact (Atlas.pr_lipschitz P.baseAction).continuous.comp continuous_snd

theorem bundleMap_open : IsOpenMap P.bundleMap := by
  intro U hU
  have he : P.bundleMap ∘ P.projection = P.pr ∘ Prod.snd := funext P.commutes
  have hs : P.bundleMap '' U = (P.pr ∘ Prod.snd) '' (P.projection ⁻¹' U) := by
    rw [← he,Set.image_comp,Set.image_preimage_eq _ P.surj]
  rw [hs]
  exact ((Atlas.pr_open P.baseAction).comp isOpenMap_snd) _ (hU.preimage P.cover.continuous)

/-- The full inverse image of a set downstairs, for arbitrary representatives. -/
theorem preimage_image (S : Set P.V) :
    P.bundleMap ⁻¹' (P.pr '' S) = P.projection '' (Prod.snd ⁻¹' S) := by
  ext x
  constructor
  · obtain ⟨z,rfl⟩ := P.surj x
    rintro ⟨v,hv,he⟩
    rw [P.commutes] at he
    obtain ⟨a,ha⟩ := (Atlas.pr_eq P.baseAction).mp he
    refine ⟨a • z,?_,coveringDeckGroup_map a z⟩
    change (a • z).2 ∈ S
    rw [P.base_apply,ha]
    exact hv
  rintro ⟨z,hz,rfl⟩
  exact ⟨z.2,hz,(P.commutes z).symm⟩

theorem fiber (v : P.V) :
    P.bundleMap ⁻¹' {P.pr v} = Set.range (fun x : P.N.X => P.projection (x,v)) := by
  rw [show ({P.pr v} : Set P.Base) = P.pr '' {v} by rw [Set.image_singleton],P.preimage_image]
  ext x
  constructor
  · rintro ⟨⟨y,w⟩,hw,rfl⟩
    change w = v at hw
    exact ⟨y,by rw [hw]⟩
  rintro ⟨y,rfl⟩
  exact ⟨(y,v),rfl,rfl⟩

def chart (p : P.V) (r : ℝ) : Set M := P.bundleMap ⁻¹' Metric.ball (P.pr p) r

theorem chart_open (p : P.V) (r : ℝ) : IsOpen (P.chart p r) :=
  Metric.isOpen_ball.preimage P.bundleMap_continuous

theorem chart_image (p : P.V) (r : ℝ) :
    P.chart p r = P.projection '' (Prod.snd ⁻¹' Metric.ball p r) := by
  unfold chart
  rw [← Atlas.pr_ball,P.preimage_image]

end RealPresentation

end Paper
end AncientKRF
end

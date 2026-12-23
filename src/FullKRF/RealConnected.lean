import FullKRF.RealLocalQuotient
import FullKRF.ConnectedLift

/-! # Preimages of connected open sets and singular fibers on the orbifold base -/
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
attribute [local instance] RealPresentation.finite
variable (P : RealPresentation G)

abbrev preserves (C : Set P.V) := Atlas.preserves P.baseAction C

theorem connected_stable (C : Set P.V) (a : P.preserves C)
    (z : P.N.total P.m) (hz : z.2 ∈ C) : (a.val • z).2 ∈ C := by
  rw [P.base_apply]
  exact (a.property z.2).mpr hz

theorem connected_chart (U : Set P.Base) (hu : IsConnected U) (ho : IsOpen U) :
    ∃ C : Set P.V, IsOpen C ∧ IsConnected C ∧ P.pr '' C = U ∧
      (∀ v ∈ C, ∀ w ∈ C, P.pr v = P.pr w ↔ ∃ a : P.preserves C, P.baseAction a.val w = v) ∧
      (let W : Set (P.N.total P.m) := Prod.snd ⁻¹' C
       letI := Atlas.restricted (W := W) (H := P.preserves C) (P.connected_stable C)
       ∃ q : W → (P.bundleMap ⁻¹' U), (∀ z, (q z).val = P.projection z.val) ∧
         IsQuotientCoveringMap q (P.preserves C)) := by
  obtain ⟨q,hq⟩ := hu.1
  obtain ⟨p,rfl⟩ := Atlas.pr_surj P.baseAction q
  let C := connectedComponentIn (P.pr ⁻¹' U) p
  have hc : IsOpen C := (ho.preimage (Atlas.pr_lipschitz P.baseAction).continuous).connectedComponentIn
  have hcon : IsConnected C := isConnected_connectedComponentIn_iff.mpr hq
  have hU : P.pr '' C = U := Atlas.component_surj hu ho hq
  have he (v : P.V) (hv : v ∈ C) (w : P.V) (hw : w ∈ C) :
      P.pr v = P.pr w ↔ ∃ a : P.preserves C, P.baseAction a.val w = v := by
    rw [Atlas.pr_eq]
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨⟨a,Atlas.preserves_component a hw hv⟩,rfl⟩
    rintro ⟨a,ha⟩
    exact ⟨a.val,ha⟩
  refine ⟨C,hc,hcon,hU,he,?_⟩
  have hm : P.projection '' (Prod.snd ⁻¹' C) = P.bundleMap ⁻¹' U := by
    rw [← hU,P.preimage_image]
  apply Atlas.local_quotient P.quotient_map (hc.preimage continuous_snd) hm (P.connected_stable C)
  intro x y hx hy
  change x.2 ∈ C at hx
  change y.2 ∈ C at hy
  rw [P.proj_eq]
  constructor
  · rintro ⟨a,rfl⟩
    rw [P.base_apply] at hx
    have ha : a ∈ P.preserves C := Atlas.preserves_component a hy hx
    exact ⟨⟨a,ha⟩,rfl⟩
  rintro ⟨a,ha⟩
  exact ⟨a.val,ha⟩

/-- A nonidentity stabilizer element of the effective Euclidean group
gives a nontrivial identification on the compact fiber. -/
theorem singular_fiber (p : P.V) (a : P.Λ p) (ha : P.baseAction a.val ≠ 1)
    (x : P.N.X) :
    P.compactAction a.val x ≠ x ∧
      P.projection (P.compactAction a.val x,p) = P.projection (x,p) := by
  refine ⟨?_,(P.fiber_quotient p _ _).mpr ⟨a,rfl⟩⟩
  intro hx
  have hn := P.free a.val (x,p) ((P.deck_apply _ _).trans (Prod.ext hx a.property))
  exact ha (by rw [hn,map_one])

end RealPresentation

end Paper
end AncientKRF
end

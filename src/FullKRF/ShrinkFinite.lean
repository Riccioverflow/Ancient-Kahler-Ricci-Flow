import FullKRF.ShrinkOrder
import DifferentialGeometry.Topology.Covering.FiniteFundamentalGroup

/-! # Finiteness without a noncollapsing assumption -/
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
open Factor DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Topology.Covering DifferentialGeometry.Topology.Covering.UniversalCover
variable [ConnectedSpace M] {f : C^∞⟮𝓡 n,M;ℝ⟯}

/-- The projection fiber lies in a compact level set of the lifted potential. -/
theorem RicciShrinker.finite_fundamentalGroup (h : RicciShrinker G f) (p : M) :
    Finite (FundamentalGroup M p) := by
  by_cases hn : n = 0
  · let : Subsingleton M := singleton_of_dim_zero hn
    let : SimplyConnectedSpace M := inferInstance
    infer_instance
  let : NeZero n := ⟨hn⟩
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : Inhabited M := ⟨p⟩
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := secondCountableTopology_of_sigmaCompact (𝓡 n)
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let P := (proj : UniversalCover M → M)
  have hc : IsCoveringMap P := proj_isCoveringMap
  have hs : Function.Surjective P :=
    DifferentialGeometry.Topology.universalCover_proj_surjective_of_pathConnected
  have hf : IsProperMap ((⇑f) ∘ P) :=
    normalizedGradientRicciSoliton_potential_isProperMap h.lift.dg
  have hsub : P ⁻¹' {p} ⊆ ((⇑f) ∘ P) ⁻¹' {f p} :=
    fun _ hx => congrArg (⇑f) (show P _ = p from hx)
  have hk : IsCompact (P ⁻¹' {p}) :=
    (hf.isCompact_preimage isCompact_singleton).of_isClosed_subset
      (isClosed_singleton.preimage hc.continuous) hsub
  have hd : IsDiscrete (P ⁻¹' {p}) := isDiscrete_iff_discreteTopology.mpr (hc p).1
  let : Finite (P ⁻¹' {p}) := (hk.finite hd).to_subtype
  obtain ⟨x,hx⟩ := hs p
  exact DifferentialGeometry.Topology.finite_fundamentalGroup_of_finite_fiber_of_simplyConnected_cover
    P hc p ⟨x,hx⟩

end Paper
end AncientKRF
end

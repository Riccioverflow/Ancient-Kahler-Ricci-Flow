import FullKRF.CompactPresentation

/-! # Identifying the universal model with an Einstein product -/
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
variable [ConnectedSpace M] {f : C^∞⟮𝓡 n,M;ℝ⟯}
variable {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] [SigmaCompactSpace S]
  {g : SmoothRiemannianMetric I S} {u₀ : C^∞⟮I,S;ℝ⟯} {q : S → M}

theorem presentation_of_model (h : RicciShrinker G f) (hc : solitonModelCovering g u₀ G f q)
    {k m : ℕ} (hdim : k + m = n) (N : RealFactor.{u} k)
    (d : N.total m ≃ₘ⟮(𝓡 k).prod (𝓡 m),I⟯ S) (he : pullbackMetricCross g d = N.bar m) :
    ∃ P : RealPresentation G, P.k = k ∧ P.m = m := by
  let p : N.total m → M := q ∘ d
  have hd : IsLocalDiffeomorph ((𝓡 k).prod (𝓡 m)) (𝓡 n) ∞ p :=
    isLocalDiffeomorph_comp (solitonModelCovering_isLocalDiffeomorph hc) d.isLocalDiffeomorph
  have hu : Function.Surjective p := (solitonModelCovering_surjective hc).comp d.surjective
  have hp : IsCoveringMap p := (solitonModelCovering_isCoveringMap hc).comp_homeomorph d.toHomeomorph
  have hm : localPullMetric G p hd = N.bar m := by
    rw [← he]
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [localPullMetric_inner,pullbackMetricCross_inner,solitonModelCovering_metric hc]
    unfold p
    rw [mfderiv_comp x ((solitonModelCovering_contMDiff hc).mdifferentiableAt (by simp))
      (d.contMDiff.mdifferentiableAt (by simp))]
    rfl
  let : SimplyConnectedSpace (N.total m) := SimplyConnectedSpace.prod _ _
  let : LocallyPathConnectedSpace N.X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin k)) _
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  let : Finite (FundamentalGroup M x) := h.finite_fundamentalGroup x
  let a := DifferentialGeometry.Topology.Covering.IsCoveringMap.deckMulEquivFundamentalGroup hp hu x
  exact ⟨⟨k,m,hdim,N,p,hd,hu,hp,hm,Finite.of_equiv _ a.symm.toEquiv⟩,rfl,rfl⟩

end Paper
end AncientKRF
end

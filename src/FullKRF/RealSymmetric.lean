import FullKRF.RealConstant
import FullKRF.SymmetricCover

/-! # The case of symmetric product covers at all times -/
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
variable [ConnectedSpace M]

omit [ConnectedSpace M] in
/-- Product covers may be chosen independently at each negative time.
No assumption of absolute curvature decay is needed here. -/
theorem RealKappa.typeI_of_symmetric_covers (h : RealKappa F κ)
    (hc : ∀ t < (0:ℝ), Nonempty (SymmetricCover (F.S.metric t))) :
    F.IsTypeI := by
  refine h.typeI_of_scalar_constant (fun t ht x y => ?_)
  obtain ⟨P⟩ := hc t ht
  exact P.scalar x y

/-- The all-slices case of Lemma 2.11 with the same bound as for shrinkers. -/
theorem lemma_2_11_all_slices (h : RealKappa F κ)
    (hc : ∀ t < (0:ℝ), Nonempty (SymmetricCover (F.S.metric t))) (p : M) :
    Finite (FundamentalGroup M p) ∧
      (Nat.card (FundamentalGroup M p) : ℝ) ≤ commonBound n κ :=
  h.typeI_order (h.typeI_of_symmetric_covers hc) p

/-- The estimate also applies to every deck group at a slice. -/
theorem SymmetricCover.deck_order (P : SymmetricCover (F.S.metric t))
    (h : RealKappa F κ) (hi : F.IsTypeI) :
    Finite (coveringDeckGroup P.projection) ∧
      (Nat.card (coveringDeckGroup P.projection) : ℝ) ≤ commonBound n κ := by
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  let : SimplyConnectedSpace (P.N.X × EuclideanSpace ℝ (Fin P.m)) :=
    SimplyConnectedSpace.prod _ _
  let : LocallyPathConnectedSpace P.N.X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin P.k)) _
  let e := DifferentialGeometry.Topology.Covering.IsCoveringMap.deckMulEquivFundamentalGroup
    P.cover P.surj p
  obtain ⟨hf,hb⟩ := h.typeI_order hi p
  rw [Nat.card_congr e.toEquiv]
  exact ⟨Finite.of_equiv _ e.symm.toEquiv,hb⟩

end Paper
end AncientKRF
end

import FullKRF.OrderBound
import KRFCover.Isometry
import DifferentialGeometry.Topology.Covering.Deck
import DifferentialGeometry.Topology.Covering.DeckDiffeomorph
import DifferentialGeometry.Topology.Covering.SimplyConnectedProduct

/-! # Real shrinker models and the deck group estimate -/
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
/-- The global point symmetries in the real classification. -/
def GlobalSymmetry (g : SmoothRiemannianMetric (𝓡 n) M) : Prop :=
  ∀ p : M, ∃ s : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M, s p = p ∧ Function.Involutive s ∧
    (∀ v : TangentSpace (𝓡 n) p, mfderiv (𝓡 n) (𝓡 n) s p v = -v) ∧
    pullbackMetricCross g s = g

/-- The compact factor, in the normalization of the paragraph after Lemma 2.3.
Dimension zero is permitted. -/
structure RealFactor (k : ℕ) where
  X : Type u
  [top : TopologicalSpace X]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin k)) X]
  [manifold : IsManifold (𝓡 k) ∞ X]
  [separated : T2Space X]
  [compact : CompactSpace X]
  [simply : SimplyConnectedSpace X]
  g : SmoothRiemannianMetric (𝓡 k) X
  symm : GlobalSymmetry g
  einstein : ∀ x (v w : TangentSpace (𝓡 k) x), ricciTensor g x v w = 1/2 * g.inner x v w

attribute [instance] RealFactor.top RealFactor.charts RealFactor.manifold RealFactor.separated
  RealFactor.compact RealFactor.simply

abbrev RealFactor.total {k : ℕ} (N : RealFactor.{u} k) (m : ℕ) := N.X × EuclideanSpace ℝ (Fin m)

abbrev RealFactor.bar {k : ℕ} (N : RealFactor.{u} k) (m : ℕ) :
    SmoothRiemannianMetric ((𝓡 k).prod (𝓡 m)) (N.total m) :=
  N.g.prod (euclideanMetric (E := EuclideanSpace ℝ (Fin m)))

/-- A finite Riemannian quotient, given by its universal Riemannian covering.
The covering transformations and their free action are recovered from the map. -/
structure RealPresentation (g : SmoothRiemannianMetric (𝓡 n) M) where
  k : ℕ
  m : ℕ
  dim : k + m = n
  N : RealFactor.{u} k
  projection : N.total m → M
  localD : IsLocalDiffeomorph ((𝓡 k).prod (𝓡 m)) (𝓡 n) ∞ projection
  surj : Function.Surjective projection
  cover : IsCoveringMap projection
  pull : localPullMetric g projection localD = N.bar m
  finite : Finite (coveringDeckGroup projection)

/-- Definition 2.5 as a membership predicate on metrics. -/
structure InRealModuli (g : SmoothRiemannianMetric (𝓡 n) M) (κ : ℝ) : Prop where
  shrink : ∃ f, RicciShrinker g f
  nc : SliceNoncollapsed g κ
  nonflat : ∃ x v w z u, paperRm g x v w z u ≠ 0
  quotient : Nonempty (RealPresentation g)

namespace RealPresentation
omit [SigmaCompactSpace M] [T2Space M]
variable (P : RealPresentation G)

theorem simply : SimplyConnectedSpace (P.N.total P.m) :=
  SimplyConnectedSpace.prod _ _

theorem free (a : coveringDeckGroup P.projection) (x : P.N.total P.m) (hx : a • x = x) :
    a = 1 := by
  let : SimplyConnectedSpace (P.N.total P.m) := P.simply
  exact coveringDeckGroup_eq_one_of_apply_eq P.cover a x hx

theorem isometry (a : coveringDeckGroup P.projection) :
    pullbackMetricCross (P.N.bar P.m) (coveringDeckGroupDiffeomorph P.localD a) =
      P.N.bar P.m :=
  coveringDeckGroup_isometry_cross P.localD P.pull a _ (fun _ => rfl)

theorem quotient_map : IsQuotientCoveringMap P.projection (coveringDeckGroup P.projection) := by
  let : SimplyConnectedSpace (P.N.total P.m) := P.simply
  let : LocallyPathConnectedSpace P.N.X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin P.k)) _
  exact isQuotientCoveringMap_coveringDeckGroup P.cover P.surj

def deckEquiv (p : M) : coveringDeckGroup P.projection ≃* FundamentalGroup M p := by
  let : SimplyConnectedSpace (P.N.total P.m) := P.simply
  let : LocallyPathConnectedSpace P.N.X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin P.k)) _
  exact DifferentialGeometry.Topology.Covering.IsCoveringMap.deckMulEquivFundamentalGroup
    P.cover P.surj p
end RealPresentation

/-- Equation (2.2), for every presentation of a member of the moduli space. -/
theorem eq_2_2 [ConnectedSpace M] (h : InRealModuli G κ) (P : RealPresentation G) :
    (Nat.card (coveringDeckGroup P.projection) : ℝ) ≤ groupBound n κ := by
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨f,hf⟩ := h.shrink
  rw [Nat.card_congr (P.deckEquiv p).toEquiv]
  exact hf.order_le h.nc p

end Paper
end AncientKRF
end

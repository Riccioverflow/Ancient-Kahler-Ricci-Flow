import FullKRF.ProductCoordinates
import FullKRF.MarkedFlows
import FullKRF.FactorConvergence

/-! # Transport comparison charts back to the named leaves of the given model -/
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

namespace MarkedFactors
variable {m d : ℕ} {D : MarkedFactors G J m}
  (hd : ProductMarking J m κ D) (h : D.HasFlows b) (p : M) (i : Fin D.count)
  (he : (D.B i).d = d) {L : FactorLimit.{u} d b}

def transportChart (φ : PartialDiffeomorph (𝓡 d) (𝓡 d) L.X (factorAt hd h p i he).X ∞) :
    PartialDiffeomorph (𝓡 d) (𝓡 (D.B i).d) L.X (D.B i).X ∞ := by
  subst d
  exact φ

variable (φ : PartialDiffeomorph (𝓡 d) (𝓡 d) L.X (factorAt hd h p i he).X ∞)

theorem transport_source : (transportChart hd h p i he φ).source = φ.source := by
  subst d
  rfl

theorem transport_center (hc : φ L.p = (factorAt hd h p i he).p) :
    transportChart hd h p i he φ L.p = D.proj i p := by
  subst d
  exact hc

theorem transport_target {R : ℝ}
    (ht : riemannianClosedBallOf (factorAt hd h p i he).g (factorAt hd h p i he).p R ⊆ φ.target) :
    riemannianClosedBallOf (D.B i).g (D.proj i p) R ⊆ (transportChart hd h p i he φ).target := by
  subst d
  change riemannianClosedBallOf (pointed hd h p i).g _ R ⊆ _ at ht
  rw [pointed_metric] at ht
  exact ht

theorem transport_pull {x : L.X} {g : SmoothRiemannianMetric (𝓡 d) L.X} {K : TangentJ (𝓡 d) L.X}
    (hp : let T := mfderiv (𝓡 d) (𝓡 d) φ x;
      (∀ v w, g.inner x v w = (factorAt hd h p i he).g.inner (φ x) (T v) (T w)) ∧
      (∀ v, T (K x v) = (factorAt hd h p i he).J (φ x) (T v))) :
    let f := transportChart hd h p i he φ
    let T := mfderiv (𝓡 d) (𝓡 (D.B i).d) f x
    (∀ v w, g.inner x v w = (D.B i).g.inner (f x) (T v) (T w)) ∧
    (∀ v, T (K x v) = D.K i (f x) (T v)) := by
  subst d
  refine ⟨fun v w => ?_,hp.2⟩
  have hg := hp.1 v w
  change g.inner x v w = (pointed hd h p i).g.inner (φ x) _ _ at hg
  rw [pointed_metric] at hg
  exact hg

end MarkedFactors

end Paper
end AncientKRF
end

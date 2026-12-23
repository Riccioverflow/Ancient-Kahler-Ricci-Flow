import KRFRank.NoncompactReduction
import KRFRank.CompactSix

/-! # Every backward limit of a noncompact six-dimensional positive Ricci factor -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set

open DifferentialGeometry.Geometry.Metric.Convergence


open Product Whole DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
set_option backward.isDefEq.respectTransparency false

variable {P : PointedRiemannianManifold.{u} (𝓡 n)} {B : TangentJ (𝓡 n) P.M}
  {u : C^∞⟮𝓡 n, P.M; ℝ⟯} {V : ℕ → TangentJ (𝓡 n) P.M}
  {p : M} {T : ℕ → ℝ} {ht : ∀ i, 0 < T i}

open Sphere


theorem Blowdown.noncompact_six (C : RicciFactor.{u} n κ) (hd : n = 6)
    (hn : ¬ CompactSpace C.N) {q : C.N}
    (h : Blowdown C.flow C.complex κ q ht P B u V) :
    SimplyConnectedSpace P.M ∧
      ∃ (G : AncientFlow (𝓡 n) P.M) (D : RicciFactor.{u} 4 (κ/4)),
        G.S.metric 0 = P.metric ∧ G.KappaSolution B κ ∧
        (∀ x, ricciRank P.metric x = 4) ∧
        CompactHermitianSymmetric D.flow D.complex ∧ Sphere.Curved (D.flow.S.metric 0) D.complex ∧
        Product.Models D 1 G B := by
  obtain ⟨t,ht',hp⟩ := (C.strict_noncompact_six hn hd).1
  obtain ⟨hl,hu⟩ := h.rank_bounds_of_strict C.solution hn ht'.le (hp t le_rfl) P.basepoint
  obtain ⟨hc,G,d,k,c,D,he,hg,hdk,_,_,hc',hr,_,_,ha,hm⟩ := h.product C.solution
  have heq := hr P.basepoint
  have ed : d = 4 := by omega
  have ek : k = 1 := by omega
  subst ed ek
  rw [pow_one] at hc'
  subst c
  exact ⟨hc,G,D,he,hg,hr,D.symmetric_four rfl,ha,hm⟩

end Backward
end AncientKRF
end

import KRFRank.PositiveSlice
import KRFRank.PositiveLift
import KRFIdentify.ProductRank

/-! # Full limiting Ricci rank gives a global compact factor on the original flow -/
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

variable {d : ℕ} {c : ℝ}

open DifferentialGeometry.Topology.Covering

/-- No splitting hypothesis is imposed on the flow. An unchanged number of
positive Ricci directions in even one marked limit forces descent of the
entire compact positive factor and of the complementary flat space. -/
theorem Blowdown.rank_alternative (h : Blowdown F J κ p ht P B u V)
    (hs : F.KappaSolution J κ) :
    ∃ (d r : ℕ), (∀ x, ricciRank P.metric x = d) ∧
      (∀ t ≤ 0, ∀ y, ricciRank (F.S.metric t) y = r) ∧
      2 ≤ d ∧ Even d ∧ Even r ∧ d ≤ r ∧
      ((d = r ∧ SimplyConnectedSpace M ∧
        ∃ (k : ℕ) (a : ℝ) (A : RicciFactor.{u} r a),
          n = r + 2*k ∧ a = κ / 4^k ∧ CompactSpace A.N ∧ Product.Models A k F J) ∨
       d + 2 ≤ r) := by
  let : Inhabited M := ⟨p⟩
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := Comparison.Volume.secondCountableTopology_of_sigmaCompact (𝓡 n)
  obtain ⟨d,_,_,C,_,he,h₂,_,hd,hc,hf⟩ := h.positive_slice hs
  obtain ⟨l,f,hsf,⟨x,_⟩,_,hp⟩ := hf.exists
  have hn := neg_nonpos.mpr (ht l).le
  obtain ⟨r,k,a,A,hnk,hr',ha,hr,hm⟩ := hs.cover_model
  have hl : d ≤ r := by
    have hle := Factor.positive_rank (F.S.metric (-T l)) (f x)
      (mfderiv (𝓡 d) (𝓡 n) f x).toLinearMap (hp x)
    rw [hr _ hn] at hle
    exact (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)).ge.trans hle
  refine ⟨d,r,hd,hr,h₂,he,hr',hl,?_⟩
  by_cases heq : d = r
  · let : CompactSpace A.N := hm.compact_of_positive_lift (C := C) heq hn hsf hp
    obtain ⟨hsc,hdown⟩ := hs.descend_compact_factor A hm
    exact Or.inl ⟨heq,hsc,k,a,A,hnk,ha,inferInstance,hdown⟩
  · obtain ⟨j,hj⟩ := he
    obtain ⟨b,hb⟩ := hr'
    exact Or.inr (by omega)

end Backward
end AncientKRF
end

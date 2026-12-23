import KRFRank.SolitonProduct
import KRFRank.LimitRank
import KRFRank.Classification

/-! # The global product and simple connectivity of the limiting shrinker -/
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

/-- The product is on the actual marked limit. It applies to its whole past.
The compact factor has positive Ricci curvature and is a gradient shrinker
on the marked slice. Compact Hermitian symmetry in higher rank is separate. -/
theorem Blowdown.product (h : Blowdown F J κ p ht P B u V) (hs : F.KappaSolution J κ) :
    SimplyConnectedSpace P.M ∧
      ∃ (G : AncientFlow (𝓡 n) P.M) (d k : ℕ) (c : ℝ) (C : RicciFactor.{u} d c),
        G.S.metric 0 = P.metric ∧ G.KappaSolution B κ ∧
        n = d + 2*k ∧ Even d ∧ 2 ≤ d ∧ c = κ / 4^k ∧
        (∀ x, ricciRank P.metric x = d) ∧ (CompactSpace M ↔ k = 0) ∧
        CompactSpace C.N ∧ Sphere.Curved (C.flow.S.metric 0) C.complex ∧
        Product.Models C k G B := by
  let : ConnectedSpace P.M := h.shrinker.connected
  obtain ⟨G,he,hg⟩ := h.ancient
  have hu : gradientRicciSoliton (G.S.metric 0) u 1 := he.symm ▸ h.shrinker.soliton
  obtain ⟨x,hx,_⟩ := h.shrinker.nonflat
  obtain ⟨hc,d,k,c,C,hd,hev,h2,hc',hr,hK,ha,hm⟩ :=
    hg.shrinking_product hu ⟨x,by rw [he]; exact hx⟩
  have hr' := hr 0 le_rfl
  rw [he] at hr'
  refine ⟨hc,G,d,k,c,C,he,hg,hd,hev,h2,hc',hr',?_,hK,ha,hm⟩
  rw [h.compact_iff_rank hs x,hr' x]
  omega

/-- When at most four real dimensions are available, a noncompact nonflat
limit must be the product of a compact symmetric curve and a complex line. -/
theorem Blowdown.small_noncompact (h : Blowdown F J κ p ht P B u V) (hs : F.KappaSolution J κ)
    (hn : ¬CompactSpace M) (hd : n ≤ 4) :
    n = 4 ∧ SimplyConnectedSpace P.M ∧
      ∃ (G : AncientFlow (𝓡 n) P.M) (C : RicciFactor.{u} 2 (κ/4)),
        G.S.metric 0 = P.metric ∧ G.KappaSolution B κ ∧
        (∀ x, ricciRank P.metric x = 2) ∧
        CompactHermitianSymmetric C.flow C.complex ∧ Sphere.Curved (C.flow.S.metric 0) C.complex ∧
        Product.Models C 1 G B := by
  obtain ⟨hc,G,d,k,c,C,he,hg,hdk,_,h2,hc',hr,hk,_,ha,hm⟩ := h.product hs
  have hk' := mt hk.mpr hn
  have ed : d = 2 := by omega
  have ek : k = 1 := by omega
  subst d k
  rw [pow_one] at hc'
  subst c
  exact ⟨by omega,hc,G,C,he,hg,hr,(C.surface rfl).1,ha,hm⟩

end Backward
end AncientKRF
end

import KRFRank.ProductLimit
import KRFSurface.Parameter

/-! # Scalar curvature of a marked limit of Ricci rank two -/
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


open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

theorem Blowdown.scalar_one (h : Blowdown F J κ p ht P B u V) (hs : F.KappaSolution J κ)
    {y : P.M} (hr : ricciRank P.metric y = 2) (z : P.M) :
    metricScalarAt P.metric z = 1 := by
  obtain ⟨_,G,d,k,c,C,he,_,_,_,_,_,hd,_,hc,ha,φ,_,hm⟩ := h.product hs
  have ed := (hd y).symm.trans hr
  subst d
  obtain ⟨f,hf⟩ := ha.normalized
  obtain ⟨x,hx⟩ := ha.curved
  obtain ⟨_,hR⟩ := complete_surface_shrinker_compact_constant_scalar (C.flow.S.metric 0) f
    zero_lt_one (by simp) hf.1 hf.2.1 ⟨x,hx.ne'⟩
  obtain ⟨q,rfl⟩ := φ.surjective z
  change metricScalarAt P.metric (φ q) = 1
  rw [← he,← metricScalar_cross (G.S.metric 0) φ,hm 0 le_rfl,metricScalarAt_productMetric,
    euclideanMetric_scalarCurvature,add_zero]
  exact hR _

theorem Blowdown.scalar_one_four (h : Blowdown F J κ p ht P B u V)
    (hs : F.KappaSolution J κ) (hn : ¬CompactSpace M) (hd : n = 4) (z : P.M) :
    metricScalarAt P.metric z = 1 := by
  obtain ⟨_,_,_,_,_,_,hr,_⟩ := h.small_noncompact hs hn hd.le
  exact h.scalar_one hs (hr z) z

end Backward
end AncientKRF
end

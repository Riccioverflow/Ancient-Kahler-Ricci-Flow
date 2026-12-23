import KRFRank.LocalAlternative
import KRFRank.OrthogonalNull

/-! # A complex sphere forces a parallel splitting of a noncompact positive Ricci factor -/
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

open TwoPlanes

theorem SphereAt.not_strict [NeZero n] (h : SphereAt J p) (hs : F.KappaSolution J κ)
    (hn : ¬ CompactSpace M) {t : ℝ} (ht' : t ≤ 0) : ¬ StrictBK (F.S.metric t) J := by
  obtain ⟨z,w,hz,hw,_,_,he⟩ := (h.null_ray_here hs hn ht').orthogonal
  exact fun hp => (hp p z w hz hw).ne' he

theorem Blowdown.rank_bounds_of_strict (h : Blowdown F J κ p ht P B u V)
    (hs : F.KappaSolution J κ) (hn : ¬ CompactSpace M) {t : ℝ} (ht' : t ≤ 0)
    (hp : StrictBK (F.S.metric t) J) (x : P.M) :
    4 ≤ ricciRank P.metric x ∧ ricciRank P.metric x + 2 ≤ n := by
  obtain ⟨_,_,d,k,_,_,_,_,he,hev,hd,_,hr,hk,_⟩ := h.product hs
  let : NeZero n := ⟨by omega⟩
  have hk' := mt hk.mpr hn
  have hne : d ≠ 2 := fun h₂ => (h.sphere_at hs ((hr x).trans h₂)).not_strict hs hn ht' hp
  obtain ⟨j,hj⟩ := hev
  rw [hr]
  omega

end Backward

open Product TwoPlanes Backward
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply

theorem Product.RicciFactor.split_of_sphere {n : ℕ} {κ t : ℝ} (C : RicciFactor.{u} n κ)
    (hd : 2 ≤ n) (hn : ¬ CompactSpace C.N) {p : C.N} (hp : SphereAt C.complex p) (ht : t < 0) :
    HasParallelSplit (C.flow.S.metric t) := by
  let : NeZero n := ⟨by omega⟩
  exact (C.split_or_positive hd hn ht).resolve_right (hp.not_strict C.solution hn ht.le)

end AncientKRF
end

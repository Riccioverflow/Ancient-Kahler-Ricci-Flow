import KRFSphere.SphericalLimit
import KRFRank.ProductLimit
import KRFRank.Nonexact

/-! # An obstruction to rank two at the marked shrinker -/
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



open Sphere.Dolbeault
variable {q : SmoothRiemannianMetric (𝓡 n) M}

omit [ConnectedSpace M] in
theorem Blowdown.compared (h : Blowdown F J κ p ht P B u V) :
    ∃ seq : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) P.M M ∞, Compared V J seq := by
  obtain ⟨_,_,D,_,_,_,hc⟩ := h.comparisons
  refine ⟨D,fun K hk => ?_⟩
  filter_upwards [(hc K hk).2] with i hi
  exact ⟨hi.1,fun x hx => (hi.2 x hx).1⟩

theorem Blowdown.no_two (h : Blowdown F J κ p ht P B u V)
    (hs : F.KappaSolution J κ) (he : ExactForm q J) (x : P.M) :
    ricciRank P.metric x ≠ 2 := by
  intro hr
  obtain ⟨_,G,d,k,c,C,_,_,_,_,_,_,hr',_,hc,ha,hm⟩ := h.product hs
  have hd : d = 2 := (hr' x).symm.trans hr
  subst d
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨by simp⟩
  obtain ⟨chart⟩ := twoCharts ha (by simp)
  obtain ⟨seq,hl⟩ := h.compared
  obtain ⟨e,hj,_⟩ := hm
  have hq : Exact q J := he
  exact hq.no_spherical_limit (hs.kahler _ le_rfl).square ha.kahler chart
    h.smooth hl e hj

theorem Blowdown.rank_of_exact (h : Blowdown F J κ p ht P B u V)
    (hs : F.KappaSolution J κ) (he : ExactForm q J) (x : P.M) :
    4 ≤ ricciRank P.metric x ∧ ricciRank P.metric x + 2 ≤ n := by
  have hn := h.no_two hs he x
  obtain ⟨_,_,d,k,_,_,_,_,hd,⟨b,hb⟩,h2,_,hr,hk,_⟩ := h.product hs
  have nc : ¬CompactSpace M := by
    intro H
    let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by
      rw [finrank_euclideanSpace_fin]
      omega⟩
    obtain ⟨α,hα⟩ := he
    have hj := hs.kahler 0 le_rfl
    apply no_exact_taming hj α
    intro y v hv
    rw [hα]
    apply q.pos
    intro hz
    have h₁ := hj.square y v
    rw [hz,map_zero,eq_neg_iff_add_eq_zero,zero_add] at h₁
    exact hv h₁
  have hne := mt hk.mpr nc
  have := hr x
  omega

end Backward
end AncientKRF
end

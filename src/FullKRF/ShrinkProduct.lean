import FullKRF.RealPull
import FullKRF.CompactShrink
import KRFRank.LeftSoliton
import KRFRank.ProductTopology
import KRFRank.CompactSplit

/-! # Passing the normalized shrinker and the weak PIC₂ condition to compact factors -/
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
open Factor
open DifferentialGeometry.Geometry.Metric.RicciSoliton
namespace CompactShrink
variable {l m : ℕ}
  {N X : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin l)) N]
  [IsManifold (𝓡 l) ∞ N] [T2Space N]
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
  [IsManifold (𝓡 m) ∞ X] [T2Space X]
  {g : SmoothRiemannianMetric (𝓡 l) N} {k : SmoothRiemannianMetric (𝓡 m) X}
local notation "Iₚ" => ModelWithCorners.prod (𝓡 l) (𝓡 m)

theorem restrict_pic (x : N) (y : X) (hp : PIC2 (paperRm (g.prod k) (x,y))) :
    PIC2 (paperRm g x) := by
  let D : TangentSpace (𝓡 l) x →ₗ[ℝ] TangentSpace Iₚ (x,y) :=
    LinearMap.inl ℝ (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))
  have hh : paperRm g x = fun a b c d =>
      paperRm (g.prod k) (x,y) (D a) (D b) (D c) (D d) := by
    funext a b c d
    rw [paperRm,paperRm,eq_inner_riem,eq_inner_riem,riemannOp_productMetric,
        SmoothRiemannianMetric.prod_inner]
    change _ = -(g.inner x d (riemannOp (leviCivitaConnection g) x a b c) + k.inner y 0 _)
    rw [map_zero,zero_apply,add_zero]
  rw [hh]
  exact hp.pull D

variable [ConnectedSpace N] [CompactSpace N] [ConnectedSpace X] [CompactSpace X]

theorem left_data (C : CompactShrink.{u} n)
    (e : (N × X) ≃ₘ⟮Iₚ,𝓡 n⟯ C.X) (he : pullbackMetricCross C.g e = g.prod k) :
    (∃ u, RicciShrinker g u) ∧ ∀ x, PIC2 (paperRm g x) := by
  let q : X := Classical.arbitrary X
  obtain ⟨u,_,hu⟩ := left_shrinker C.soliton.equation e he q
  have hc : RiemannianMetricComplete g := by constructor; infer_instance
  obtain ⟨_,hn⟩ := gradientRicciSoliton_exists_normalized hc hu zero_lt_one
  rw [scaleMetric_one_eq] at hn
  have hp := (C.soliton.pull_model e C.pic).2
  rw [he] at hp
  exact ⟨⟨_,hn.1,hn.2.1,hn.2.2⟩,fun x => restrict_pic x q (hp _)⟩

end CompactShrink

end Paper
end AncientKRF
end

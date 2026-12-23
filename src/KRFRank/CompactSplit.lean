import KRFRank.LeafMetric

/-! # Global product from an orthogonal tangent splitting on a compact simply connected manifold -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M]
  {J : TangentJ (𝓡 n) M}

open TwoPlanes Rectangles Factor
open Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) M}

/-- There is no Riemannian product of two compact connected positive-dimensional manifolds.
No compatibility with a complex structure is assumed. -/
def NoCompactSplit (G : SmoothRiemannianMetric (𝓡 n) M) : Prop :=
  ∀ (l m : ℕ) [NeZero l] [NeZero m]
    (N X : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin l)) N]
    [IsManifold (𝓡 l) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
    [IsManifold (𝓡 m) ∞ X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
    (g : SmoothRiemannianMetric (𝓡 l) N) (k : SmoothRiemannianMetric (𝓡 m) X)
    (e : (N × X) ≃ₘ⟮(𝓡 l).prod (𝓡 m),𝓡 n⟯ M), pullbackMetricCross G e ≠ g.prod k

variable [SigmaCompactSpace M] [ConnectedSpace M] [CompactSpace M] [SimplyConnectedSpace M]
  [NeZero n]

theorem TwoPlanes.TangentReflection.splitting (D : TangentReflection g) (h : D.Parallel)
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (ha : D.HasRank 1 k) (hb : D.HasRank (-1) l) :
    ¬ NoCompactSplit g := by
  intro hs
  let : NeZero k := ⟨hk.ne'⟩
  let : NeZero l := ⟨hl.ne'⟩
  have hc : RiemannianMetricComplete g := by constructor; infer_instance
  obtain ⟨m,hm⟩ := D.metric_product h hc
  let p := Classical.arbitrary M
  obtain ⟨a,b,h₁,h₂,e,he⟩ := hm.diffeomorphism ha hb p
  let : CompactSpace (Leaf m p) := hm.law.compact hm.smooth.continuous p
  let : CompactSpace (Leaf (Function.swap m) p) := hm.swap.law.compact hm.swap.smooth.continuous p
  let : ConnectedSpace (Leaf m p) := hm.law.connected hm.smooth.continuous p
  let : ConnectedSpace (Leaf (Function.swap m) p) := hm.swap.law.connected hm.swap.smooth.continuous p
  let x : Leaf m p := ⟨p,hm.law.diag _⟩
  let y : Leaf (Function.swap m) p := ⟨p,hm.law.diag _⟩
  exact hs k l (Leaf m p) (Leaf (Function.swap m) p)
    (sliceLeft (pullbackMetricCross g e) y) (sliceRight (pullbackMetricCross g e) x) e
    (hm.fixed_blocks he x y)

end AncientKRF
end

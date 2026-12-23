import FullKRF.ComparisonStretch
import DifferentialGeometry.Topology.Manifold.OpenEmbedding
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

/-! # Restricting a comparison map so that both closures fit the required radii -/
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
variable {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    {x : M} {y : N} {ε r δ : ℝ}
    {J : TangentJ (𝓡 n) M} {L : TangentJ (𝓡 n) N}
    {A : SmoothRiemannianMetric (𝓡 n) M} {K : TangentJ (𝓡 n) M}
open TopologicalSpace DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup TensorField.tangentSpaceNormedSpace

theorem restrict_comparison [SigmaCompactSpace M] (f : PartialDiffeomorph (𝓡 n) (𝓡 n) M N ∞)
    (hε : 0 < ε) (hr : 0 < r) (hinner : ε⁻¹-ε < r) (houter : r < ε⁻¹)
    (hp : f x = y)
    (hc : IsCompact (riemannianClosedBallOf G x r))
    (hs : riemannianClosedBallOf G x r ⊆ f.source)
    (hi : riemannianClosedBallOf H y (ε⁻¹-ε) ⊆ f '' riemannianBallOf G x r)
    (ho : f '' riemannianClosedBallOf G x r ⊆ riemannianBallOf H y ε⁻¹) :
    ∃ C : PointedComparison G x H y ε, (C.U : Set M) = riemannianBallOf G x r ∧
      ∀ z : C.U, (C.φ z).val = f z.val := by
  let U : Opens M := ⟨riemannianBallOf G x r,Metric.isOpen_riemannianBallOf G x r⟩
  have hub : (U : Set M) ⊆ riemannianClosedBallOf G x r :=
    fun z hz => le_of_lt (show riemannianEDistOf G x z < ENNReal.ofReal r from hz)
  have hu := hub.trans hs
  let F : U → N := fun z => f z.val
  have hf : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ F :=
    isLocalDiffeomorph_restrict_open (f := f) U (fun z =>
      PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ f (hu z.property))
  let φ := DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage F hf
    (fun a b h => Subtype.ext (f.injOn (hu a.property) (hu b.property) h))
  have hi' : riemannianBallOf H y (ε⁻¹-ε) ⊆ (hf.image : Set N) := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hi (show z ∈ riemannianClosedBallOf H y (ε⁻¹-ε) from
      le_of_lt (show riemannianEDistOf H y z < ENNReal.ofReal (ε⁻¹-ε) from hz))
    exact ⟨⟨w,hw⟩,rfl⟩
  have ho' : closure (hf.image : Set N) ⊆ riemannianBallOf H y ε⁻¹ := by
    have hcl := (hc.image_of_continuousOn (f.contMDiffOn.continuousOn.mono hs)).isClosed
    refine (closure_minimal ?_ hcl).trans ho
    rintro _ ⟨w,rfl⟩
    exact ⟨w,hub w.property,rfl⟩
  have hx : x ∈ U := by
    change riemannianEDistOf G x x < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  have hi'' : riemannianBallOf G x (ε⁻¹-ε) ⊆ (U : Set M) :=
    fun z hz => lt_of_lt_of_le (show riemannianEDistOf G x z < ENNReal.ofReal (ε⁻¹-ε) from hz)
      (ENNReal.ofReal_le_ofReal hinner.le)
  have ho'' : closure (U : Set M) ⊆ riemannianBallOf G x ε⁻¹ :=
    fun _ hz => lt_of_le_of_lt (closure_minimal hub hc.isClosed hz)
      ((ENNReal.ofReal_lt_ofReal_iff (hr.trans houter)).mpr houter)
  exact ⟨⟨hε,U,hf.image,hi'',hi',ho'',ho',hx,φ,hp⟩,rfl,fun _ => rfl⟩

end Paper
end AncientKRF
end

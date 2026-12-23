import KRFRank.LeafAtlas

/-! # The two leaves give global smooth product coordinates -/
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
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] 

open TwoPlanes Rectangles
open Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) M}

namespace TwoPlanes.TangentReflection
variable {D : TangentReflection g} {c : ℝ} {m : M → M → M}

variable {k j : ℕ}
local notation "Vk" => EuclideanSpace ℝ (Fin k)
local notation "Vj" => EuclideanSpace ℝ (Fin j)
local notation "I₄" => ModelWithCorners.prod (𝓡 k) (𝓡 j)
namespace MetricProduct

theorem leaf (h : D.MetricProduct c m) (hd : D.HasRank c k)
    (p : M) :
    ∃ _ : ChartedSpace Vk (Leaf m p), IsManifold (𝓡 k) ∞ (Leaf m p) ∧
      ContMDiff (𝓡 k) I₁ ∞ (Subtype.val : Leaf m p → M) ∧
      ContMDiff I₁ (𝓡 k) ∞ (h.law.project p) := by
  let a := fun x : Leaf m p => Classical.choice (h.chart hd x)
  exact ⟨LeafChart.atlasOf a,LeafChart.manifold a,LeafChart.inclusion a,
    LeafChart.lift a (h.law.continuous h.smooth.continuous p) (h.smooth_proj p)⟩

theorem diffeomorphism (h : D.MetricProduct c m) (hd : D.HasRank c k)
    (he' : D.HasRank (-c) j) (p : M) :
    ∃ (_ : ChartedSpace Vk (Leaf m p)) (_ : ChartedSpace Vj (Leaf (Function.swap m) p)),
      IsManifold (𝓡 k) ∞ (Leaf m p) ∧ IsManifold (𝓡 j) ∞ (Leaf (Function.swap m) p) ∧
      ∃ e : (Leaf m p × Leaf (Function.swap m) p) ≃ₘ⟮I₄,I₁⟯ M,
        ∀ x y, m (e x) (e y) = e (x.1,y.2) := by
  obtain ⟨a,ha,hi,hpr⟩ := h.leaf hd p
  obtain ⟨b,hb,hj,hqr⟩ := h.swap.leaf he' p
  let e : (Leaf m p × Leaf (Function.swap m) p) ≃ₘ⟮I₄,I₁⟯ M :=
    { toEquiv := (h.law.equiv p).symm
      contMDiff_toFun := h.smooth.comp ((hi.comp contMDiff_fst).prodMk (hj.comp contMDiff_snd))
      contMDiff_invFun := hpr.prodMk hqr }
  exact ⟨a,b,ha,hb,e,fun x y => h.law.rect x.1 x.2 y.1 y.2⟩

end MetricProduct
end TwoPlanes.TangentReflection
end AncientKRF
end

import KRFRank.LeafFrame
import KRFRank.LeafSpace
import KRFRank.SurfaceInverse

/-! # The projection through a point has a smooth image of the prescribed dimension -/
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

local notation "I₂" => ModelWithCorners.prod (𝓡 n) (𝓡 n)

variable {k : ℕ}
local notation "Vk" => EuclideanSpace ℝ (Fin k)
namespace MetricProduct

theorem smooth (h : D.MetricProduct c m) :
    ContMDiff I₂ I₁ ∞ (fun z : M × M => m z.1 z.2) :=
  contMDiff_fst.comp h.iso.smooth

theorem smooth_proj (h : D.MetricProduct c m) (p : M) :
    ContMDiff I₁ I₁ ∞ (fun x => m x p) :=
  h.smooth.comp (contMDiff_id.prodMk contMDiff_const)

theorem chart (h : D.MetricProduct c m) (hd : D.HasRank c k)
    {p : M} (x : Leaf m p) :
    Nonempty (LeafChart k En (Subtype.val : Leaf m p → M) x) := by
  let i : Leaf m p → M := Subtype.val
  let pr := h.law.project p
  have hp : Continuous pr := h.law.continuous h.smooth.continuous p
  have hpr : ContMDiff I₁ I₁ ∞ (i ∘ pr) := h.smooth_proj p
  obtain ⟨A,L,ha,hl⟩ := hd (i x)
  obtain ⟨e,ho,he,_,hv⟩ := h.first (i x)
  let f := fun y : M => A (e.symm y)
  let inv := fun z : Vk => pr (e (L z))
  have ht : i x ∈ e.target := he ▸ e.map_source ho
  have h₀ : e.symm (i x) = 0 := (congrArg e.symm he.symm).trans (e.left_inv ho)
  have hu : f (i x) = 0 := (congrArg A h₀).trans (map_zero A)
  have h₁ : Tendsto (fun y => e.symm (i y)) (𝓝 x) (𝓝 0) := by
    rw [← h₀]
    exact ((e.symm.mdifferentiableAt (by simp) ht).continuousAt.comp
      (continuous_subtype_val.continuousAt (x := x))).tendsto
  have h₂ : Tendsto L (𝓝 0) (𝓝 0) := by simpa only [map_zero] using L.continuous.tendsto 0
  apply LeafChart.exists_of_inverse continuous_subtype_val f inv
  · filter_upwards [(continuous_subtype_val.continuousAt (x := x)) (e.open_target.mem_nhds ht),
      h₁.eventually hv] with y hy hv'
    refine ⟨(A.contDiff.contDiffAt.contMDiffAt).comp (i y)
      (e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds hy)),?_⟩
    apply Subtype.ext
    change m (e (L (A (e.symm (i y))))) p = i y
    rw [hl,← hv',h.law.left,show e (e.symm (i y)) = i y from e.right_inv hy]
    exact y.2
  rw [hu]
  filter_upwards [h₂ (e.open_source.mem_nhds ho),h₂.eventually hv] with z hz hv'
  have hL : ContMDiffAt (𝓡 k) I₁ ∞ (fun y => e (L y)) z :=
    (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hz)).comp z L.contDiff.contDiffAt.contMDiffAt
  refine ⟨hp.continuousAt.comp hL.continuousAt,(hpr _).comp z hL,?_⟩
  change A (e.symm (m (e (L z)) p)) = z
  have hP : D.project c (i x) (L z) = L z := (hl _).symm.trans (congrArg L (ha z))
  rw [← h.law.same p x,hv',hP,show e.symm (e (L z)) = L z from e.left_inv hz,ha]

end MetricProduct
end TwoPlanes.TangentReflection
end AncientKRF
end

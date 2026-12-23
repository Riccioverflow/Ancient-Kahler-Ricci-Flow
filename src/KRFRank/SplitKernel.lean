import KRFRank.FrameTransport
import KRFRank.PlaneDensity

/-! # Recovering the unordered pair of projectors even at a repeated Ricci eigenvalue -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I


variable {e : Fin 4 → TangentSpace I x}

def contrast (g : SmoothRiemannianMetric I M) (x : M)
    (e : Fin 4 → TangentSpace I x) (u v : TangentSpace I x) : ℝ :=
  part g x (e 0) (e 1) u v - part g x (e 2) (e 3) u v

def splitKernel (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (x : M)
    (u v z w : TangentSpace I x) : ℝ :=
  (4 * metricScalarAt g x * paperRm g x u (J x v) z (J x w) -
    8 * ricciTensor g x u v * ricciTensor g x z w) / density g x

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E]
    [FiniteDimensional ℝ E] in
theorem Adapted.contrast_first (he : Adapted g J x e) :
    contrast g x e (e 0) (e 0) = 1 := by
  norm_num [contrast,part,he.orth]

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E]
    [FiniteDimensional ℝ E] in
theorem Adapted.contrast_second (he : Adapted g J x e) :
    contrast g x e (e 2) (e 2) = -1 := by
  norm_num [contrast,part,he.orth]

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem area_J (hk : IsKahler g J) {a b : TangentSpace I x}
    (hb : b = J x a) (u v : TangentSpace I x) :
    area g x a b u (J x v) = part g x a b u v := by
  have hh := hk.orthogonal x a (J x v)
  rw [hk.square,map_neg] at hh
  rw [area,part,hb,hk.orthogonal,← hh]
  ring

omit [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
theorem ProductAt.holomorphic (he : ProductAt g J x e) (hk : IsKahler g J)
    (u v z w : TangentSpace I x) :
    paperRm g x u (J x v) z (J x w) =
      part g x (e 0) (e 1) u v * part g x (e 0) (e 1) z w * hol g J x (e 0) +
      part g x (e 2) (e 3) u v * part g x (e 2) (e 3) z w * hol g J x (e 2) := by
  rw [he.formula,area_J hk he.first,area_J hk he.first,area_J hk he.second,area_J hk he.second]
  rfl

omit [I.Boundaryless] in
theorem ProductSlice.positive (h : ProductSlice g J) (x) (v : TangentSpace I x) (hv : v ≠ 0) :
    0 < ricciTensor g x v v := by
  obtain ⟨α,ha,hl⟩ := h.lower
  exact (mul_pos ha (g.pos x _ hv)).trans_le (hl x v)

theorem ProductSlice.density_pos (h : ProductSlice g J) (x) : 0 < density g x := by
  obtain ⟨e,he,_⟩ := h.split x
  exact he.density_pos h.dim (h.positive x)

theorem ProductSlice.split_kernel (h : ProductSlice g J) (he : ProductAt g J x e)
    (u v z w : TangentSpace I x) :
    splitKernel g J x u v z w = contrast g x e u v * contrast g x e z w := by
  rw [splitKernel,div_eq_iff (h.density_pos x).ne',he.holomorphic h.kahler,
    he.scalar h.dim,he.ricci h.dim,he.ricci h.dim,he.density_eq h.dim,contrast,contrast]
  ring

end AncientKRF.TwoPlanes
end

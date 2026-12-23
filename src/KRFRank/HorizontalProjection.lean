import KRFRank.HorizontalSet
import KRFRank.ChartRadial

/-! # The set of maximizing directions meets every fiber -/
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
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

local notation "TM" => TangentBundle I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentBundle I M)} {m : ℝ}


namespace HorizontalSet
variable (h : HorizontalSet g S)
include h
omit [BoundarylessManifold I M] [CompleteSpace E]

omit [I.Boundaryless] in
theorem scalar_test {p : TM} (hp : p ∈ S) (f : Fn) :
    ∃ q ∈ S, f q.proj ≤ f p.proj ∧ ∀ w, mvfderiv (I := I) (f : M → ℝ) q.proj w = 0 := by
  obtain ⟨q,hq,hh,hz⟩ := h.test p hp 0 f
  have he : metricNabla0S g (0 : B₂) = 0 := by
    simpa only [zero_smul] using metricNabla0S_smul g 0 (0 : B₂)
  refine ⟨q,hq,?_,fun w => ?_⟩
  · change (0:ℝ) - _ ≤ 0 - _ at hh
    exact (sub_le_sub_iff_left 0).mp hh
  rw [← hz,he]
  rfl

variable [CompactSpace M]

theorem open_proj : IsOpen ((fun q : TM => q.proj) '' S) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p,hp,rfl⟩
  let x := p.proj
  let β := Classical.arbitrary (SmoothBumpFunction I x)
  let a := extChartAt I x
  have hs : a.source ∈ 𝓝 x := extChartAt_source_mem_nhds x
  let W := a.source ∩ {y | β =ᶠ[𝓝 y] 1}
  have hW : W ∈ 𝓝 x := inter_mem hs (eventually_eventually_nhds.mpr β.eventuallyEq_one)
  obtain ⟨d,hd,hc⟩ := chartCost_near β hW
  have ha : ContinuousAt a x := continuousAt_extChartAt x
  have hr : ∀ᶠ y in 𝓝 x, ‖a x - a y‖^2 < d := by
    have hn : ContinuousAt (fun y => ‖a x - a y‖^2) x :=
      (continuousAt_const.sub ha).norm.pow 2
    exact hn.eventually (Iio_mem_nhds (by simpa using hd))
  change ∀ᶠ y in 𝓝 x, y ∈ (fun q : TM => q.proj) '' S
  filter_upwards [ha.eventually hc,hW,hr] with y hy hy' hyr
  let f : Fn := ⟨chartCost β (a y),chartCost_smooth β (a y)⟩
  obtain ⟨q,hq,hl,hz⟩ := h.scalar_test hp f
  have hq' : q.proj ∈ W := by
    apply hy
    apply hl.trans
    change chartCost β (a y) x ≤ d
    rw [chartCost_eq β β.eq_one]
    exact hyr.le
  have hc' := chartCost_radial (r := a y) hq'.1 hq'.2 (hasDerivAt_id' _) (chartCost_smooth β _)
  have ht : 1 * (2 * ‖a q.proj - a y‖^2) = 0 := hc'.symm.trans (hz _)
  have hv : a q.proj = a y := by simpa [sub_eq_zero] using ht
  exact ⟨q,hq,a.injOn hq'.1 hy'.1 hv⟩

theorem projects [ConnectedSpace M] (x : M) : ∃ q ∈ S, q.proj = x := by
  have hc := (h.compact.image (FiberBundle.continuous_proj E (TangentSpace I))).isClosed
  have ht := IsClopen.eq_univ ⟨hc,h.open_proj⟩ (h.nonempty.image (fun q : TM => q.proj))
  exact (show x ∈ (fun q : TM => q.proj) '' S by rw [ht]; trivial)

end HorizontalSet

end AncientKRF.TwoPlanes
end

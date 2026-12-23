import KRFInfinity.Train
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}


namespace Infinity
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open Set Filter Harnack Harnack.Height
open scoped Topology
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
  {p : M} [SigmaCompactSpace M] [ConnectedSpace M]
  {h : EternalKappaSolution S J κ}
namespace Train
variable (B : Train J κ)

omit [BoundarylessManifold I M] [I.Boundaryless] [ConnectedSpace M] in
theorem bound (i : ℕ) (s : ℝ) (y : M) :
    metricScalarAt ((B.term i).metric s) y ∈ Icc (0:ℝ) B.Q⁻¹ := by
  change (B.term i).scalar s y ∈ _
  rw [term,shift_scalar]
  obtain ⟨a,b⟩ := B.peak.bounds (B.time i+s/level B.S B.p) y
  exact ⟨mul_nonneg (inv_nonneg.mpr B.pos.le) a,
    mul_le_of_le_one_right (inv_nonneg.mpr B.pos.le) b⟩

omit [ConnectedSpace M] in
theorem curvature (i : ℕ) (s : ℝ) (y : M) :
    rmNorm ((B.term i).metric s) y ≤ 2 * (Module.finrank ℝ E : ℝ)^2 * B.Q⁻¹ := by
  have j := B.h.kahler (B.time i+s/B.Q)
  have b := B.h.bk (B.time i+s/B.Q) y
  have u := pointwise_pinching (j.scale B.pos) y (b.scale j B.pos)
  exact u.2.trans (mul_le_mul_of_nonneg_left (B.bound i s y).2 (by positivity))

omit [ConnectedSpace M] in
theorem window (i : ℕ) : EternalKappaSolution (B.term i) J κ := by
  have hq := B.pos
  refine ⟨fun t => (B.h.complete _).scaleMetric _ hq, shift_smooth B.h _ hq,
    shift_equation B.h _ hq, fun t => (B.h.kahler _).scale hq,
    fun t x => (B.h.bk _ x).scale (B.h.kahler _) hq,
    ⟨_,?_,B.curvature i⟩, fun t => (noncollapse_scale_iff _ hq κ).mpr (B.h.nc _)⟩
  positivity

end Train

end Infinity
end AncientKRF

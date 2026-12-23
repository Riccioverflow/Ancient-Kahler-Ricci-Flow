import KRFDescent.Joint
import KRFDescent.Bounds

/-! # The induced Kähler flow on a complex line factor complement. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.VectorField

namespace AncientKRF.Descent
open Product
set_option maxHeartbeats 900000
local notation "R" => 𝓘(ℝ,ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

variable [CompleteSpace E] [SigmaCompactSpace M] [I.Boundaryless]
  {g : ℝ → SmoothRiemannianMetric I M} {κ : ℝ}
  {A : TangentJ ((I.prod R).prod R) ((M × ℝ) × ℝ)}

theorem solution_factor (h : EternalKappaSolution ⟨fun t => planeMetric (g t)⟩ A κ)
    (r : Rotates A) (c : ∀ t, RiemannianMetricComplete (g t)) :
    EternalKappaSolution ⟨g⟩ (project (project A)) (κ/4) := by
  obtain ⟨b,b0,bd⟩ := h.bounded
  refine ⟨c, joint_factor (joint_factor h.smooth),?_, fun t => kahler_factor (h.kahler t) r,
    fun t x => bk_factor (h.kahler t) r x (h.bk t _),⟨b,b0,?_⟩,?_⟩
  · intro t x v w
    have d := h.equation t ((x,0),0) ((v,0),0) ((w,0),0)
    change HasDerivAt (fun s => (planeMetric (g s)).inner ((x,0),0) ((v,0),0) ((w,0),0))
      (-2 * metricRicciAt (planeMetric (g t)) ((x,0),0) (vec2 ((v,0),0) ((w,0),0))) t at d
    rw [plane_ricci (g t) x v w] at d
    exact d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
      (plane_pair (g s) x v w).symm)
  · intro t x
    exact (plane_norm (g t) ((x,0),0)).symm.trans_le (bd t _)
  · intro t
    rw [show κ/4 = κ/2/2 by ring]
    exact half_noncollapsed (g t)
      (half_noncollapsed ((g t).prod (euclideanMetric (E := ℝ))) (h.nc t))

end AncientKRF.Descent

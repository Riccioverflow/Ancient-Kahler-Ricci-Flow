import KRFProduct.Horizontal

/-! # The time-independent orthogonal line descends to the first factor. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.VectorField

namespace AncientKRF.Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
set_option maxHeartbeats 800000

theorem CommonUnit.slice {g : ℝ → SmoothRiemannianMetric I M}
    {Z : SmoothField (I.prod 𝓘(ℝ,ℝ)) (M × ℝ)}
    (h : CommonUnit (fun t => (g t).prod (euclideanMetric (E := ℝ))) Z)
    (hz : ∀ x, (Z x).2 = 0) :
    CommonUnit g (Product.slice Z 0) := by
  refine ⟨?_,fun t => slice_parallel (g t) Z (h.parallel t) hz,?_⟩
  · intro x
    have a := h.unit (x,0)
    rw [prod_inner,hz,zero_mul,add_zero] at a
    exact a
  · intro t x v
    have a := h.dual t (x,0) (v,0)
    rw [prod_inner (g t) (x,0) (Z _) (v,0),prod_inner (g 0) (x,0) (Z _) (v,0),hz,zero_mul,add_zero,add_zero] at a
    exact a

end AncientKRF.Product

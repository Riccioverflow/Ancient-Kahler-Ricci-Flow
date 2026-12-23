import KRFDescent.Section

/-! # Curvature on horizontal vectors. -/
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

variable [I.Boundaryless]

theorem paper_horizontal (g : SmoothRiemannianMetric I M) (x : M) (s : ℝ)
    (u v w z : TangentSpace I x) :
    paperRm (g.prod (euclideanMetric (E := ℝ))) (x,s) (u,0) (v,0) (w,0) (z,0) =
      paperRm g x u v w z := by
  let a := euclideanMetric (E := ℝ)
  unfold paperRm
  rw [eq_inner_riem (g.prod a) (x,s) (u,0) (v,0) (w,0) (z,0),
    eq_inner_riem g x u v w z,riemannOp_productMetric g a (x,s) (u,0) (v,0) (w,0)]
  erw [prod_inner g (x,s) (z,0) _]
  change -(g.inner x z (riemannOp (leviCivitaConnection g) x u v w) +
    (0 : ℝ) * _) = _
  rw [zero_mul,add_zero]

theorem ricci_horizontal (g : SmoothRiemannianMetric I M) (x : M) (s : ℝ)
    (v w : TangentSpace I x) :
    ricciTensor (g.prod (euclideanMetric (E := ℝ))) (x,s) (v,0) (w,0) =
      ricciTensor g x v w := by
  let a := euclideanMetric (E := ℝ)
  have eq : ricciTensor a s 0 0 = 0 := by
    rw [← inner_ricciSharp, map_zero]
  rw [ricciTensor_productMetric g a (x,s) (v,0) (w,0)]
  change ricciTensor g x v w + ricciTensor a s 0 0 = _
  rw [eq,add_zero]

end AncientKRF.Descent

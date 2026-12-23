import KRFProduct.Fiber

/-! # Descent of a parallel horizontal field. -/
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
set_option maxHeartbeats 700000

theorem fiber_eq (g : SmoothRiemannianMetric I M)
    (Z : SmoothField (I.prod 𝓘(ℝ,ℝ)) (M × ℝ))
    (h : ParallelField (g.prod (euclideanMetric (E := ℝ))) Z)
    (x : M) (r : ℝ) : (Z (x,r)).1 = slice Z 0 x := by
  apply LeviCivita.Koszul.eq_of_inner_eq g (x := x)
  intro v
  obtain ⟨V,e⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x v
  rw [← e]
  exact fiber_pair g Z h V x r

theorem slice_parallel (g : SmoothRiemannianMetric I M)
    (Z : SmoothField (I.prod 𝓘(ℝ,ℝ)) (M × ℝ))
    (h : ParallelField (g.prod (euclideanMetric (E := ℝ))) Z)
    (hz : ∀ x, (Z x).2 = 0) :
    ParallelField g (slice Z 0) := by
  let W := productVectorField (slice Z 0) (0 : SmoothField 𝓘(ℝ,ℝ) ℝ)
  have eq : Z = W := by
    ext p
    exact Prod.ext (fiber_eq g Z h p.1 p.2) (hz p)
  intro x v
  have a := h (x,0) (v,0)
  rw [eq, leviCivita_productVectorField_apply g _ (slice Z 0) 0 (x,0) (v,0)] at a
  exact congrArg Prod.fst a

end AncientKRF.Product

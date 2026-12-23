import KRFDescent.Factor
import KRFProduct.Fiber

/-! # A parallel endomorphism has constant horizontal block along a line. -/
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

theorem vertical_horizontal (g : SmoothRiemannianMetric I M) (V : SmoothField I M)
    (x : M) (s : ℝ) :
    leviCivitaConnection (g.prod (euclideanMetric (E := ℝ))) (horizontal V) (x,s) (0,1) = 0 := by
  unfold horizontal
  rw [leviCivita_productVectorField_apply g (euclideanMetric (E := ℝ)) V 0 (x,s) (0,1)]
  apply Prod.ext
  · exact map_zero _
  · change leviCivitaConnection (euclideanMetric (E := ℝ)) 0 s 1 = 0
    rw [CovariantDerivative.zero]
    rfl

theorem ParallelOperator.project_along {g : SmoothRiemannianMetric I M}
    {A : TangentJ (I.prod R) (M × ℝ)}
    (h : ParallelOperator (g.prod (euclideanMetric (E := ℝ))) A)
    (x : M) (r : ℝ) (v : TangentSpace I x) :
    (A (x,r) (v,0)).1 = project A x v := by
  apply LeviCivita.Koszul.eq_of_inner_eq g (x := x)
  intro w
  obtain ⟨V,rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x v
  obtain ⟨W,rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x w
  let b := g.prod (euclideanMetric (E := ℝ))
  let Z : SmoothField (I.prod R) (M × ℝ) := ⟨fun y => A y (horizontal V y),h.smooth _⟩
  let f := fun p : M × ℝ => b.inner p (Z p) (horizontal W p)
  have eq (s : ℝ) : f (x,s) = g.inner x (Z (x,s)).1 (W x) :=
    horizontal_pair g x s _ _
  change g.inner x (Z (x,r)).1 (W x) = g.inner x (Z (x,0)).1 (W x)
  rw [← eq,← eq]
  apply vertical_const f ((Metric.contMDiff_metric_inner b Z (horizontal W)).mdifferentiable (by simp))
  intro s
  have dz : leviCivitaConnection b Z (x,s) (0,1) = 0 := by
    refine (h.parallel (horizontal V) _ _).trans ?_
    rw [vertical_horizontal,map_zero]
  unfold f
  rw [metric_deriv b Z (horizontal W) (x,s) (0,1),dz]
  have dw : leviCivitaConnection b (horizontal W) (x,s) (0,1) = 0 := vertical_horizontal g W x s
  rw [dw]
  simp only [map_zero,zero_apply,zero_add]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem action_sum (L : ((E × ℝ) × ℝ) →ₗ[ℝ] ((E × ℝ) × ℝ)) (v q : E) (u w : ℝ)
    (hh : L ((v,0),0) = ((q,0),0)) (he : L ((0,1),0) = -((0,0),1))
    (hr : L ((0,0),1) = ((0,1),0)) :
    L ((v,u),w) = ((q,w),-u) := by
  have hv : (((v,u),w) : (E × ℝ) × ℝ) =
      ((v,0),0) + u • ((0,1),0) + w • ((0,0),1) := by ext <;> simp
  rw [hv,map_add,map_add,map_smul,map_smul,hh,he,hr]
  ext <;> simp

theorem plane_action {g : SmoothRiemannianMetric I M}
    {A : TangentJ ((I.prod R).prod R) ((M × ℝ) × ℝ)}
    (k : IsKahler (planeMetric g) A) (r : Rotates A)
    (p : (M × ℝ) × ℝ) (v : TangentSpace I p.1.1) (u w : ℝ) :
    A p ((v,u),w) = ((project (project A) p.1.1 v,w),-u) := by
  rcases p with ⟨⟨x,s⟩,t⟩
  let p := ((x,s),t)
  have h := operator k
  have hh : A p ((v,0),0) = ((project (project A) x v,0),0) := by
    refine (complement k r p v).trans ?_
    unfold p
    erw [h.project_along (x,s) t (v,0),h.projected.project_along x s v]
    rfl
  have he : A p ((0,1),0) = -((0,0),1) := by
    have eq := k.square p ((0,0),1)
    rw [r p] at eq
    exact eq
  exact action_sum (E := E) (A p) v (project (project A) x v) u w hh he (r p)

end AncientKRF.Descent
end

import KRFDescent.Operator

/-! # Orthogonal complement of the paired flat directions. -/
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

abbrev planeMetric (g : SmoothRiemannianMetric I M) :=
  (g.prod (euclideanMetric (E := ℝ))).prod (euclideanMetric (E := ℝ))


def Rotates (A : TangentJ ((I.prod R).prod R) ((M × ℝ) × ℝ)) : Prop := ∀ p, A p ((0,0),1) = ((0,1),0)

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
theorem horizontal_ext (p : ((M × ℝ) × ℝ)) (w : TangentSpace ((I.prod R).prod R) p)
    (a : w.1.2 = 0) (b : w.2 = 0) : w = ((w.1.1,0),0) :=
  Prod.ext (Prod.ext rfl a) b

theorem flat_outer (g : SmoothRiemannianMetric I M) (p : ((M × ℝ) × ℝ)) (w : TangentSpace ((I.prod R).prod R) p) :
    (planeMetric g).inner p w ((0,0),1) = w.2 := by
  rw [prod_inner _ p w ((0,0),1)]
  change ((g.prod (euclideanMetric (E := ℝ))).inner p.1 w.1) 0 + w.2 * (1 : ℝ) = _
  rw [map_zero,zero_add,mul_one]

theorem flat_inner (g : SmoothRiemannianMetric I M) (p : ((M × ℝ) × ℝ)) (w : TangentSpace ((I.prod R).prod R) p) :
    (planeMetric g).inner p w ((0,1),0) = w.1.2 := by
  rw [horizontal_pair _ p.1 p.2 w (0,1), prod_inner g p.1 w.1 (0,1)]
  change (g.inner p.1.1 w.1.1) 0 + w.1.2 * (1 : ℝ) = _
  rw [map_zero,zero_add,mul_one]

variable {g : SmoothRiemannianMetric I M} {A : TangentJ ((I.prod R).prod R) ((M × ℝ) × ℝ)}

/-- An orthogonal complex structure fixing the vertical plane preserves
the horizontal bundle. Only the defining rotation on one generator is used. -/
theorem complement (k : IsKahler (planeMetric g) A) (r : Rotates A)
    (p : ((M × ℝ) × ℝ)) (v : TangentSpace I p.1.1) :
    A p ((v,0),0) = (((A p ((v,0),0)).1.1,0),0) := by
  let u : TangentSpace ((I.prod R).prod R) p := ((v,0),0)
  let e : TangentSpace ((I.prod R).prod R) p := ((0,0),1)
  apply horizontal_ext
  · have h := k.orthogonal p u e
    rw [show A p e = ((0,1),0) from r p, flat_inner g p (A p u)] at h
    exact h.trans (flat_outer g p u)
  · have h := k.orthogonal p u (A p e)
    rw [k.square,map_neg,show A p e = ((0,1),0) from r p,
      flat_inner g p u] at h
    change -(planeMetric g).inner p (A p u) e = 0 at h
    exact (flat_outer g p (A p u)).symm.trans (neg_eq_zero.mp h)

theorem restrict_complex (k : IsKahler (planeMetric g) A) (r : Rotates A)
    (x : M) (v : TangentSpace I x) :
    A ((x,0),0) ((v,0),0) = ((project (project A) x v,0),0) :=
  complement k r ((x,0),0) v

theorem kahler_factor (k : IsKahler (planeMetric g) A) (r : Rotates A) :
    IsKahler g (project (project A)) := by
  have op := (operator k).projected.projected
  refine ⟨?_,?_,fun Y hY => op.smooth ⟨Y,hY⟩,fun Y hY => op.parallel ⟨Y,hY⟩⟩
  · intro x v
    have e := k.square ((x,0),0) ((v,0),0)
    erw [restrict_complex k r x v,restrict_complex k r x (project (project A) x v)] at e
    exact congrArg (fun w => w.1.1) e
  · intro x v w
    have e := k.orthogonal ((x,0),0) ((v,0),0) ((w,0),0)
    rw [restrict_complex k r x v,restrict_complex k r x w] at e
    have eq (a b : TangentSpace I x) :
        (planeMetric g).inner ((x,0),0) ((a,0),0) ((b,0),0) = g.inner x a b :=
      (horizontal_pair (g.prod (euclideanMetric (E := ℝ))) (x,0) 0 ((a,0),0) (b,0)).trans
        (horizontal_pair g x 0 (a,0) b)
    exact (eq _ _).symm.trans (e.trans (eq v w))

end AncientKRF.Descent

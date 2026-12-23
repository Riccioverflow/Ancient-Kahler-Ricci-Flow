import KRFProduct.Horizontal

/-! # Horizontal tests and restriction along a constant level in a real product. -/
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

theorem inclusion_smooth (s : ℝ) : ContMDiff I (I.prod R) ∞ (fun x : M => (x,s)) :=
  contMDiff_id.prodMk contMDiff_const

theorem inclusion_deriv (s : ℝ) (x : M) (v : TangentSpace I x) :
    mfderiv I (I.prod R) (fun y : M => (y,s)) x v = (v,0) := by
  have a : MDifferentiableAt I I id x := mdifferentiableAt_id
  have b : MDifferentiableAt I R (fun _ : M => s) x := mdifferentiableAt_const
  change mfderiv I (I.prod R) (fun y : M => (id y,s)) x v = _
  rw [mfderiv_prodMk a b,mfderiv_id,mfderiv_const]
  rfl

theorem restriction_deriv (s : ℝ) (x : M) (v : TangentSpace I x)
    {f : M × ℝ → ℝ} (d : MDifferentiableAt (I.prod R) R f (x,s)) :
    mfderiv I R (fun y => f (y,s)) x v = mfderiv (I.prod R) R f (x,s) (v,0) := by
  let i := fun y : M => (y,s)
  have di := (inclusion_smooth (I := I) (M := M) s).mdifferentiableAt (x := x) (by simp)
  change mfderiv I R (f ∘ i) x v = _
  rw [mfderiv_comp x (show MDifferentiableAt (I.prod R) R f (i x) from d) di]
  exact congrArg (mfderiv (I.prod R) R f (x,s)) (inclusion_deriv s x v)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

def horizontal (V : SmoothField I M) : SmoothField (I.prod R) (M × ℝ) :=
  productVectorField V (0 : SmoothField R ℝ)

theorem horizontal_pair (g : SmoothRiemannianMetric I M)
    (x : M) (s : ℝ) (w : TangentSpace (I.prod R) (x,s)) (z : TangentSpace I x) :
    (g.prod (euclideanMetric (E := ℝ))).inner (x,s) w (z,0) = g.inner x w.1 z := by
  rw [prod_inner g (x,s) w (z,0)]
  change g.inner x w.1 z + w.2 * (0 : ℝ) = _
  rw [mul_zero,add_zero]

theorem horizontal_cov (g : SmoothRiemannianMetric I M) (V : SmoothField I M)
    (x : M) (s : ℝ) (v : TangentSpace I x) :
    leviCivitaConnection (g.prod (euclideanMetric (E := ℝ))) (horizontal V) (x,s) (v,0)
      = (leviCivitaConnection g V x v,0) := by
  unfold horizontal
  rw [leviCivita_productVectorField_apply g (euclideanMetric (E := ℝ)) V 0 (x,s) (v,0)]
  apply Prod.ext
  · rfl
  · exact map_zero _

end AncientKRF.Descent

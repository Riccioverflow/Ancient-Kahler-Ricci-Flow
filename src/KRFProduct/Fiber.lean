import KRFProduct.Slice

/-! # Constancy along the vertical fibers. -/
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
set_option maxHeartbeats 700000

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem vertical_const (f : M × ℝ → ℝ)
    (df : MDifferentiable (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) f)
    (x : M) (h : ∀ s : ℝ, mfderiv (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) f (x,s) (0,1) = 0)
    (r : ℝ) : f (x,r) = f (x,0) := by
  let γ := fun s : ℝ => (x,s)
  have d (s : ℝ) : MDifferentiableAt 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,ℝ)) γ s :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  apply is_const_of_deriv_eq_zero (f := f ∘ γ) (fun s =>
    mdifferentiableAt_iff_differentiableAt.mp ((df (γ s)).comp s (d s))) _ r 0
  intro s
  have ds : mfderiv 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,ℝ)) γ s (1 : ℝ) = (0,1) := by
    have c : MDifferentiableAt 𝓘(ℝ,ℝ) I (fun _ : ℝ => x) s := mdifferentiableAt_const
    have i : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) id s := mdifferentiableAt_id
    change mfderiv 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,ℝ)) (fun t : ℝ => (x,id t)) s (1 : ℝ) = _
    rw [mfderiv_prodMk c i, mfderiv_const, mfderiv_id]
    rfl
  rw [← Flat.mfderiv_curve, mfderiv_comp s (df _) (d s)]
  change mfderiv (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) f (γ s) (mfderiv 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,ℝ)) γ s (1 : ℝ)) = 0
  rw [ds]
  exact h s

variable [T2Space M]

theorem fiber_pair (g : SmoothRiemannianMetric I M)
    (Z : SmoothField (I.prod 𝓘(ℝ,ℝ)) (M × ℝ))
    (h : ParallelField (g.prod (euclideanMetric (E := ℝ))) Z)
    (V : SmoothField I M) (x : M) (r : ℝ) :
    g.inner x (Z (x,r)).1 (V x) = g.inner x (Z (x,0)).1 (V x) := by
  let a := euclideanMetric (E := ℝ)
  let b := g.prod a
  let W := productVectorField V (0 : SmoothField 𝓘(ℝ,ℝ) ℝ)
  let f := fun p : M × ℝ => b.inner p (Z p) (W p)
  have eq (s : ℝ) : f (x,s) = g.inner x (Z (x,s)).1 (V x) := by
    unfold f b a
    rw [prod_inner]
    change g.inner x (Z (x,s)).1 (V x) + (Z (x,s)).2 * (0 : ℝ) = _
    rw [mul_zero,add_zero]
  rw [← eq, ← eq]
  apply vertical_const f ((Metric.contMDiff_metric_inner b Z W).mdifferentiable (by simp))
  intro s
  have dw : leviCivitaConnection b W (x,s) (0,1) = 0 := by
    unfold b W
    rw [leviCivita_productVectorField_apply g a V 0 (x,s) (0,1)]
    apply Prod.ext
    · exact map_zero _
    · change leviCivitaConnection a 0 s 1 = 0
      rw [CovariantDerivative.zero]
      rfl
  unfold f
  rw [leviCivitaConnection_isMetricCompatible b (Y := Z) (Z := W)
    (Z.contMDiff.mdifferentiableAt (by simp)) (W.contMDiff.mdifferentiableAt (by simp))
    (mem_univ (x,s)) (0,1)]
  change b.inner (x,s) (leviCivitaConnection b Z (x,s) (0,1)) (W (x,s)) +
    b.inner (x,s) (Z (x,s)) (leviCivitaConnection b W (x,s) (0,1)) = 0
  have dz : leviCivitaConnection b Z (x,s) (0,1) = 0 := h _ _
  rw [dw, dz]
  simp

end AncientKRF.Product

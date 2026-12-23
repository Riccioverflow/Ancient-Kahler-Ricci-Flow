import KRFFlat.Euler

/-! # Vanishing of continuous radial energy at homogeneity minus two. -/
noncomputable section
open Bundle Manifold Set Function Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial
namespace AncientKRF.Flat
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [CompleteSpace E] in
theorem mfderiv_curve (f : ℝ → E) (t : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) f t (1 : ℝ) = deriv f t := by
  rw [mfderiv_eq_fderiv]
  rfl

omit [CompleteSpace E] [IsManifold I ∞ M] [I.Boundaryless] in
theorem euler_velocity {e : PartialDiffeomorph I 𝓘(ℝ,E) M E 1} {γ : ℝ → M}
    {t : ℝ} {u : E} (hx : γ t ∈ e.source) (d : MDifferentiableAt 𝓘(ℝ,ℝ) I γ t)
    (h : ∀ᶠ s in 𝓝 t, e (γ s) = s • u) :
    euler e (γ t) = t • (mfderiv 𝓘(ℝ,ℝ) I γ t (1 : ℝ)) := by
  have md := mdifferentiableAt_of_isInvertible_mfderiv (chart_deriv_inv hx)
  have m := mfderiv_comp t md d
  have et : (e : M → E) ∘ γ =ᶠ[𝓝 t] fun z => z • u := h
  have hlin : HasDerivAt (fun z : ℝ => z • u) u t := by
    simpa using (hasDerivAt_id' t).smul_const u
  have val : mfderiv I 𝓘(ℝ,E) e (γ t) (mfderiv 𝓘(ℝ,ℝ) I γ t (1 : ℝ)) = u := by
    have eg := DFunLike.congr_fun m (1 : ℝ)
    exact eg.symm.trans ((mfderiv_curve _ _).trans ((et.deriv_eq).trans hlin.deriv))
  apply (chart_deriv_inv hx).inverse_apply_eq.mpr
  rw [map_smul, val]
  exact h.self_of_nhds

theorem radial_ode_zero (f : ℝ → ℝ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ f t ∧ t * deriv f t = -2 * f t) :
    f 1 = 0 := by
  let q : ℝ → ℝ := fun t => t^2 * f t
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt q 0 t := by
    obtain ⟨d,eq⟩ := h t ht
    apply (((hasDerivAt_id' t).pow 2).mul d.hasDerivAt).congr_deriv
    dsimp
    linear_combination t * eq
  have hc : ContinuousOn q (Icc 0 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨_,_,z⟩ := exists_hasDerivAt_eq_slope q (fun _ => 0) zero_lt_one hc
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  simpa [q] using z.symm

omit [CompleteSpace E] [IsManifold I ∞ M] [I.Boundaryless] in
theorem vanish_along {γ : ℝ → M} {R : (x : M) → TangentSpace I x} {F : M → ℝ}
    (d : ∀ t ∈ Icc (0:ℝ) 1, MDifferentiableAt 𝓘(ℝ,ℝ) I γ t)
    (v : ∀ t ∈ Icc (0:ℝ) 1, R (γ t) = t • (mfderiv 𝓘(ℝ,ℝ) I γ t (1 : ℝ)))
    (e : ∀ t ∈ Icc (0:ℝ) 1, MDifferentiableAt I 𝓘(ℝ,ℝ) F (γ t) ∧
      mfderiv I 𝓘(ℝ,ℝ) F (γ t) (R (γ t)) = (-2 : ℝ) * F (γ t)) :
    F (γ 1) = 0 := by
  apply radial_ode_zero (F ∘ γ)
  intro t ht
  obtain ⟨md,eq⟩ := e t ht
  refine ⟨mdifferentiableAt_iff_differentiableAt.mp (md.comp t (d t ht)), ?_⟩
  have h := mfderiv_curve (F ∘ γ) t
  rw [mfderiv_comp t md (d t ht)] at h
  rw [v t ht, map_smul] at eq
  exact (congrArg (fun a : ℝ => t * a) h.symm).trans eq

end AncientKRF.Flat

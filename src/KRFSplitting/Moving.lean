import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.PositiveRicci

/-! # Differentiation on a finite-dimensional fiber by testing vectors. -/
noncomputable section
namespace AncientKRF.Moving
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem diff_apply {A : ℝ → V →L[ℝ] W} {t : ℝ}
    (h : ∀ v, DifferentiableAt ℝ (fun s => A s v) t) : DifferentiableAt ℝ A t := by
  let b := Module.finBasis ℝ V
  let c (i : Fin (Module.finrank ℝ V)) : V →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  let L (i : Fin (Module.finrank ℝ V)) := ContinuousLinearMap.smulRightL ℝ V W (c i)
  have ha : A = fun s => ∑ i, L i (A s (b i)) := by
    funext s
    ext v
    rw [sum_apply]
    change A s v = ∑ i, b.repr v i • A s (b i)
    simpa only [map_sum, map_smul] using
      (congrArg (A s) (b.sum_repr v)).symm
  rw [ha]
  exact DifferentiableAt.fun_sum fun i _ =>
    (L i).differentiableAt.comp t (h (b i))

theorem deriv_of_apply {A : ℝ → V →L[ℝ] W} {B : V →L[ℝ] W} {t : ℝ}
    (h : ∀ v, HasDerivAt (fun s => A s v) (B v) t) :
    HasDerivAt A B t := by
  have hd := (diff_apply (A := A) fun v => (h v).differentiableAt).hasDerivAt
  refine hd.congr_deriv ?_
  ext v
  have hv := hd.clm_apply (hasDerivAt_const t v)
  simpa only [map_zero, add_zero] using hv.unique (h v)

theorem pair_deriv {A : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {B : V → V → ℝ}
    {t : ℝ} (h : ∀ v w, HasDerivAt (fun s => A s v w) (B v w) t)
    {v w : ℝ → V} {u z : V} (hv : HasDerivAt v u t) (hw : HasDerivAt w z t) :
    HasDerivAt (fun s => A s (v s) (w s))
      (B (v t) (w t) + A t u (w t) + A t (v t) z) t := by
  have hd := (diff_apply (A := A) fun a => diff_apply (A := fun s => A s a)
    fun b => (h a b).differentiableAt).hasDerivAt
  have hf := (hd.clm_apply (hasDerivAt_const t (v t))).clm_apply (hasDerivAt_const t (w t))
  have hfix := hf.unique (h _ _)
  simp only [map_zero, add_zero] at hfix
  have hp := (hd.clm_apply hv).clm_apply hw
  rw [add_apply, hfix] at hp
  exact hp

end AncientKRF.Moving

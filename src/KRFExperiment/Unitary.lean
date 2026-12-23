import KRFExperiment.Pinching

/-! # Independent adapted frames and the real scalar normalization -/
noncomputable section
open Manifold Bundle
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature

namespace AncientKRF

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V} {m : ℕ}

def adapted (J : V →ₗ[ℝ] V) (u : Fin m → V) : Fin m ⊕ Fin m → V :=
  Sum.elim u (J ∘ u)

/-- The four complex vectors are divided by √2 in a unitary frame.
Multilinearity puts the combined factor 1/4 outside the tensor. -/
def unitaryValue (T : V → V → V → V → ℝ) (J : V →ₗ[ℝ] V) (x y : V) : ℂ :=
  extendCurvature T (holVec J x) (starVec (holVec J y))
    (starVec (holVec J x)) (holVec J y) / 4

theorem unitaryValue_eq (h : KahlerIdentities T J) (x y : V) :
    unitaryValue T J x y = (bisec T J x y : ℂ) := by
  rw [unitaryValue, complex_bisection h]
  ring

theorem adapted_sum (h : KahlerIdentities T J) (u v : Fin m → V)
    {ι : Type*} [Fintype ι] (a b : ι ≃ (Fin m ⊕ Fin m)) :
    ∑ i, ∑ j, bisec T J (adapted J u (a i)) (adapted J v (b j)) =
      4 * ∑ i, ∑ j, bisec T J (u i) (v j) := by
  rw [a.sum_comp (fun i => ∑ j, bisec T J (adapted J u i) (adapted J v (b j)))]
  have reindex (x : V) := b.sum_comp (fun j => bisec T J x (adapted J v j))
  simp_rw [reindex]
  simp only [Fintype.sum_sum_type, adapted, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply, h.b_J, h.b_J_right, Finset.sum_add_distrib]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- For two independently chosen unitary frames the double trace is R/2.
The equivalences simply enumerate the two real adapted frames. -/
theorem unitary_trace {g : SmoothRiemannianMetric I M} {K : TangentJ I M}
    (hk : IsKahler g K) (x : M) (u v : Fin m → TangentSpace I x)
    (a b : Fin (Module.finrank ℝ E) ≃ (Fin m ⊕ Fin m))
    (hu : ∀ i j, g.inner x (adapted (K x) u (a i)) (adapted (K x) u (a j)) =
      if i = j then 1 else 0)
    (hv : ∀ i j, g.inner x (adapted (K x) v (b i)) (adapted (K x) v (b j)) =
      if i = j then 1 else 0) :
    2 * (∑ i, ∑ j, unitaryValue (paperRm g x) (K x) (u i) (v j)) =
      (metricScalarAt g x : ℂ) := by
  let e := adapted (K x) u ∘ a
  let f := adapted (K x) v ∘ b
  have hf : ∀ i j, g.inner x (K x (f i)) (K x (f j)) = if i = j then 1 else 0 :=
    fun i j => (hk.orthogonal x _ _).trans (hv i j)
  have alg := hk.identities x
  have s := adapted_sum alg u v a b
  change ∑ i, ∑ j, bisec _ _ (e i) (f j) = _ at s
  simp_rw [alg.b_sectional (e _) (f _)] at s
  simp only [Finset.sum_add_distrib] at s
  change mixedTrace (paperRm g x) e f + mixedTrace (paperRm g x) e (K x ∘ f) = _ at s
  rw [mixedTrace_metric g x e f hu hv, mixedTrace_metric g x e (K x ∘ f) hu hf] at s
  have q : 2 * (∑ i, ∑ j, bisec (paperRm g x) (K x) (u i) (v j)) =
      metricScalarAt g x := by linarith
  simp_rw [unitaryValue_eq alg]
  exact_mod_cast q

end AncientKRF
end

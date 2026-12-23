import DifferentialGeometry.Geometry.Connection.Laplacian.ExteriorEndomorphism

/-! # Lowering an endomorphism index in a fixed Riemannian vector bundle

The local frame computation adapts DifferentialGeometry/Geometry/Metric/
ExteriorEndomorphismBundle.lean (Apache-2.0). The present construction acts
on the original vector bundle in arbitrary dimension.
-/
noncomputable section
open Bundle Manifold Filter
open scoped Bundle Manifold ContDiff RealInnerProductSpace Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Connection

namespace AncientKRF.Lowering

section Fiber
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def lower (A : V →L[ℝ] V) : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
  ContinuousLinearMap.uncurryLeft
    ((ContinuousMultilinearMap.ofSubsingletonₗᵢ ℝ V (G' := ℝ) (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap.comp
      ((innerSL ℝ).comp A))

theorem lower_eval (A : V →L[ℝ] V) (v : Fin 2 → V) :
    lower A v = ⟪A (v 0), v 1⟫ := rfl

def lowerLinear : (V →L[ℝ] V) →ₗ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ where
  toFun := lower
  map_add' := by
    intro A B
    ext v
    simp only [lower_eval, add_apply, inner_add_left]
  map_smul' := by
    intro r A
    ext v
    simp only [lower_eval, RingHom.id_apply, smul_apply, real_inner_smul_left, smul_eq_mul]

end Fiber

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 1 F V]

open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
theorem smooth_lower (A : ∀ x, V x →L[ℝ] V x)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) 1
      (fun x => TotalSpace.mk' (F →L[ℝ] F) x (A x))) :
    ContMDiff I
      (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin 2 => F) ℝ)) 1
      (fun x => TotalSpace.mk'
        (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => F) ℝ)
        (E := Bundle.continuousMultilinearMap ℝ 2 F V) x (lower (A x))) := by
  let b := Module.finBasis ℝ F
  rw [contMDiff_multilinearSection_iff_coord V 1 b]
  intro σ x
  let e := trivializationAt F V x
  let Y (i : Fin 2) := e.localFrame b (σ i)
  have hY (i) : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1 (T% (Y i)) x :=
    contMDiffAt_localFrame_of_mem (I := I) 1 e b (σ i) (mem_baseSet_trivializationAt F V x)
  have h := ((hA x).clm_bundle_apply (hY 0)).inner_bundle (hY 1)
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x)] with y hy
  rw [continuousMultilinearMap_basis_repr]
  change lower (A y) (fun i => e.symmL ℝ y (b (σ i))) = _
  rw [lower_eval]
  simp only [Y, Trivialization.localFrame_apply_of_mem_baseSet e b hy,
    Trivialization.basisAt, Module.Basis.map_apply, Trivialization.symmL_apply _ hy]
  rfl

end AncientKRF.Lowering

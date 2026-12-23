import FullKRF.ComparisonStretch
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens

/-! # Ambient partial diffeomorphism of a chart between two open subsets -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

variable {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    {x : M} {y : N} {ε r R L : ℝ}

namespace PointedComparison
omit [SigmaCompactSpace M] [T2Space M] [T2Space N]
variable (C : PointedComparison G x H y ε)

def ambient : PartialDiffeomorph (𝓡 n) (𝓡 n) M N ∞ := by
  let : Nonempty C.U := ⟨⟨x,C.source_point⟩⟩
  let : Nonempty C.V := ⟨⟨y,C.target_point⟩⟩
  let f := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.liftTargetOpen
    C.φ.symm.toPartialDiffeomorph rfl
  exact DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.liftTargetOpen f.symm rfl

theorem ambient_source : C.ambient.source = C.U := rfl
theorem ambient_target : C.ambient.target = C.V := rfl

theorem ambient_apply (z : C.U) : C.ambient z.val = (C.φ z).val := by
  let : Nonempty C.U := ⟨z⟩
  change (C.φ (Function.invFun (Subtype.val : C.U → M) z.val)).val = _
  rw [Function.leftInverse_invFun C.U.isOpenEmbedding'.injective]

theorem ambient_symm (z : C.V) : C.ambient.symm z.val = (C.φ.symm z).val := by
  rw [← C.ambient.left_inv' (show (C.φ.symm z).val ∈ C.ambient.source from (C.φ.symm z).property),
    C.ambient_apply,C.φ.apply_symm_apply]
  rfl

theorem ambient_deriv (z : C.U) (v : TangentSpace (𝓡 n) z) :
    mfderiv (𝓡 n) (𝓡 n) C.ambient z.val v = mfderiv (𝓡 n) (𝓡 n) C.φ z v := by
  have h := mfderiv_comp_apply z (C.ambient.mdifferentiableAt (by simp)
    (show z.val ∈ C.ambient.source from z.property))
    ((contMDiff_subtype_val (I := 𝓡 n) (U := C.U) (n := ∞)).mdifferentiableAt (by simp)) v
  rw [mfderiv_subtype_val_apply,
    show (C.ambient : M → N) ∘ Subtype.val = Subtype.val ∘ C.φ from funext C.ambient_apply,
    mfderiv_comp_apply z ((contMDiff_subtype_val (I := 𝓡 n) (U := C.V)
      (n := ∞)).mdifferentiableAt (by simp)) (C.φ.contMDiff.mdifferentiableAt (by simp)),
    mfderiv_subtype_val_apply] at h
  exact h.symm

end PointedComparison

end Paper
end AncientKRF
end

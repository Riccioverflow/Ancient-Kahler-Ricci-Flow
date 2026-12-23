import FullKRF.PowerPullback
import FullKRF.FormBounds
import FullKRF.ChartRegion

/-! # Form comparison along a parametrized submanifold of a pointed chart -/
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

open DifferentialGeometry.Topology
variable {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    {x : M} {y : N} {ε a R S : ℝ} {m : ℕ}


variable {K : TangentJ (𝓡 n) N} {d : ℕ} {X : Type u}
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [IsManifold (𝓡 d) ∞ X]
omit [SigmaCompactSpace M]
open FormPower
namespace PointedComparison
variable (C : PointedComparison G x H y ε)


variable {f : X → C.U} {g : X → N}

omit [IsManifold (𝓡 d) ∞ X] [T2Space M] [T2Space N] in
theorem source_diff (hf : ContMDiff (𝓡 d) (𝓡 n) ∞ f)
    (z : X) (v : TangentSpace (𝓡 d) z) :
    mfderiv (𝓡 d) (𝓡 n) (Subtype.val ∘ f : X → M) z v =
      (show TangentSpace (𝓡 n) (f z).val from mfderiv (𝓡 d) (𝓡 n) f z v) := by
  rw [mfderiv_comp z (contMDiff_subtype_val (n := ∞) (I := 𝓡 n) (U := C.U) |>.mdifferentiable (by simp) _)
    (hf.mdifferentiable (by simp) _)]
  exact mfderiv_subtype_val_apply (I := 𝓡 n) C.U (f z) _

omit [IsManifold (𝓡 d) ∞ X] [T2Space M] [T2Space N] in
theorem target_diff (hf : ContMDiff (𝓡 d) (𝓡 n) ∞ f)
    (z : X) (v : TangentSpace (𝓡 d) z) :
    mfderiv (𝓡 d) (𝓡 n) (Subtype.val ∘ (C.φ ∘ f) : X → N) z v =
      (show TangentSpace (𝓡 n) (C.φ (f z)).val from
        mfderiv (𝓡 n) (𝓡 n) C.φ (f z) (mfderiv (𝓡 d) (𝓡 n) f z v)) := by
  rw [mfderiv_comp z (contMDiff_subtype_val (n := ∞) (I := 𝓡 n) (U := C.V) |>.mdifferentiable (by simp) _)
    ((C.φ.contMDiff.comp hf).mdifferentiable (by simp) _),
    mfderiv_comp z (C.φ.contMDiff.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _)]
  exact mfderiv_subtype_val_apply (I := 𝓡 n) C.V (C.φ (f z)) _

omit [IsManifold (𝓡 d) ∞ X] in
theorem compare_pull (k : IsKahler H K)
    (he : ∀ z : C.U, C.complexSq J K z + C.errorSq z ≤ ε^2)
    (hε : (n : ℝ) * ε ≤ 1/2)
    (hf : ContMDiff (𝓡 d) (𝓡 n) ∞ f) (hg : Subtype.val ∘ (C.φ ∘ f) = g)
    (z : X) (v w : TangentSpace (𝓡 d) z)
    (hv : H.inner (g z) (mfderiv (𝓡 d) (𝓡 n) g z v) (mfderiv (𝓡 d) (𝓡 n) g z v) ≤ 1)
    (hw : H.inner (g z) (mfderiv (𝓡 d) (𝓡 n) g z w) (mfderiv (𝓡 d) (𝓡 n) g z w) ≤ 1) :
    |pull (n := d) G J (Subtype.val ∘ f) z v w - pull (n := d) H K g z v w| ≤
      4*((n:ℝ)+1)*ε := by
  subst g
  rw [C.target_diff hf] at hv hw
  have ht := C.kahler_pair k he (by simpa using hε) (f z)
    (mfderiv (𝓡 d) (𝓡 n) f z v) (mfderiv (𝓡 d) (𝓡 n) f z w) hv hw
  rw [finrank_euclideanSpace_fin] at ht
  rw [abs_sub_comm]
  simp only [pull,LinearMap.compl₁₂_apply,ContinuousLinearMap.coe_coe,form_apply,
    C.target_diff hf,C.source_diff hf]
  exact ht

end PointedComparison

end Paper
end AncientKRF
end

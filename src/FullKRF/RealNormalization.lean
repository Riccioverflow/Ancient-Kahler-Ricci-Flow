import FullKRF.ShrinkQuotient

/-! # The normalized potential on the Einstein product -/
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
open DifferentialGeometry.Geometry.Operator

theorem CompactShrink.potential_of_einstein {k : ℕ} (C : CompactShrink.{u} k)
    (he : ∀ x (v w : TangentSpace (𝓡 k) x),
      ricciTensor C.g x v w = 1/2 * C.g.inner x v w) (x : C.X) :
    C.ψ x = (k:ℝ)/2 := by
  have hs (y : C.X) : metricScalarAt C.g y = (k:ℝ)/2 := by
    have hr : RealPropagation.RicNonneg C.g y := (C.pic y).ricci y
    obtain ⟨e,_,ho,_,_,_⟩ := hr.eigenframe
    rw [metricScalarAt_eq_sum_ricciTensor_orthonormal C.g e ho]
    simp [he,ho]
    ring
  obtain ⟨z,_,hz⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty C.ψ.contMDiff.continuous.continuousOn
  have hm : IsLocalMax (⇑C.ψ) z := Eventually.of_forall fun y => hz (mem_univ y)
  have hg : gradFun C.g C.ψ z = 0 := gradientFun_eq_zero_of_isLocalMax C.g hm
    (C.ψ.contMDiff.mdifferentiable (by simp) z)
  have ht := C.soliton.normalized z
  rw [hs,normGradSqFun_def,hg,map_zero,add_zero] at ht
  have hw := C.soliton.normalized x
  rw [hs] at hw
  exact le_antisymm ((show C.ψ x ≤ C.ψ z from hz (mem_univ x)).trans_eq ht.symm)
    ((le_add_of_nonneg_right (normGradSqFun_nonneg C.g C.ψ x)).trans_eq hw)

def Centered (P : RealPresentation G)
    (u₀ : C^∞⟮𝓡 n,M;ℝ⟯) : Prop :=
  ∀ p, u₀ (P.projection p) = (P.k:ℝ) / 2 + ‖p.2‖ ^ 2 / 4

omit [SigmaCompactSpace M] [T2Space M] in
theorem ShrinkCover.centered {f : C^∞⟮𝓡 n,M;ℝ⟯} (P : ShrinkCover G f)
    (hs : GlobalSymmetry P.C.g)
    (he : ∀ x (v w : TangentSpace (𝓡 P.k) x),
      ricciTensor P.C.g x v w = 1/2 * P.C.g.inner x v w) :
    Centered (P.toPresentation hs he) f := by
  intro p
  change f (P.projection p) = (P.k:ℝ) / 2 + ‖p.2‖ ^ 2 / 4
  rw [P.potential,P.C.potential_of_einstein he]

end Paper
end AncientKRF
end

import FullKRF.ChildPlacement

/-! # Compatibility of factor projections under regrouping -/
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

open CompactBlock
namespace Placement
variable {A B C : CompactBlock.{u}} (P : Placement G J C) (s : Split C A B)
omit [SigmaCompactSpace M] [T2Space M]

def proj (x : M) : C.X := (P.e.symm x).1

theorem smooth_proj : ContMDiff (𝓡 n) (𝓡 C.d) ∞ P.proj :=
  contMDiff_fst.comp P.e.symm.contMDiff

theorem surjective [Nonempty M] : Function.Surjective P.proj := by
  intro y
  let x := Classical.arbitrary M
  refine ⟨P.e (y,(P.e.symm x).2),?_⟩
  unfold proj
  rw [P.e.symm_apply_apply]

theorem left_proj (x : M) : (P.left s).proj x = (s.e.symm (P.proj x)).1 := rfl

theorem right_proj (x : M) : (P.left s.swap).proj x = (s.e.symm (P.proj x)).2 := rfl

theorem split_eq (x y : M) :
    P.proj x = P.proj y ↔ (P.left s).proj x = (P.left s).proj y ∧
      (P.left s.swap).proj x = (P.left s.swap).proj y := by
  simp only [left_proj]
  exact s.e.symm.injective.eq_iff.symm.trans Prod.ext_iff

theorem combine (x y : M) :
    ∃ z, (P.left s).proj z = (P.left s).proj x ∧
      (P.left s.swap).proj z = (P.left s.swap).proj y := by
  let q := ((P.left s).proj x,(P.left s.swap).proj y)
  refine ⟨P.e (s.e q,(P.e.symm x).2),?_⟩
  rw [left_proj,right_proj]
  have h : P.proj (P.e (s.e q,(P.e.symm x).2)) = s.e q := by
    unfold proj
    rw [P.e.symm_apply_apply]
  rw [h,s.e.symm_apply_apply]
  exact ⟨rfl,rfl⟩

end Placement

end Paper
end AncientKRF
end

import FullKRF.CrossRigid

/-! # Parallel extensions of inverse first order data are inverse isometries -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M]


namespace Paper.Cross
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] {k : SmoothRiemannianMetric (𝓡 n) N}
open Geodesic.Naturality.LocalIsometry

local notation "I" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) M} {p : M} {s r : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M}

open Filter TopologicalSpace
open scoped Topology

variable {U : Set M} {a b : M → N}



local notation "En" => EuclideanSpace ℝ (Fin n)


variable {q : N} {d : N → M}

omit [T2Space M] [T2Space N] in
theorem compose_iso (ha : ∀ x, IsoAt g k x a) (hd : ∀ y, IsoAt k g y d) (x : M) :
    IsoAt g g x (d ∘ a) := by
  refine ⟨(ha x).1.comp I M (hd _).1,?_⟩
  intro v w
  have h := mfderiv_comp_apply x ((hd (a x)).1.mdifferentiableAt (by simp))
    ((ha x).1.mdifferentiableAt (by simp))
  rw [h,h]
  exact ((ha x).2 _ _).trans ((hd (a x)).2 _ _)

omit [T2Space N] in
theorem left_inv [PreconnectedSpace M] (U₀ : En ≃L[ℝ] En) (ha : ∀ x, IsoAt g k x a) (hd : ∀ y, IsoAt k g y d)
    (hp : a p = q) (hq : d q = p)
    (hL : (mfderiv I I a p : En →L[ℝ] En) = U₀.toContinuousLinearMap)
    (hD : (mfderiv I I d q : En →L[ℝ] En) = U₀.symm.toContinuousLinearMap) :
    Function.LeftInverse d a := by
  have hi (x : M) : IsoAt g g x id := by
    refine ⟨(Diffeomorph.refl I M ∞).isLocalDiffeomorph x,?_⟩
    intro v w
    rw [mfderiv_id]
    rfl
  have h : EqOn (d ∘ a) id univ := by
    apply rigid_open isOpen_univ isPreconnected_univ (mem_univ p)
      (fun x _ => compose_iso ha hd x) (fun x _ => hi x)
    · exact (congrArg d hp).trans hq
    apply ContinuousLinearMap.ext
    intro v
    rw [mfderiv_comp_apply p ((hd (a p)).1.mdifferentiableAt (by simp))
      ((ha p).1.mdifferentiableAt (by simp)),mfderiv_id]
    let D (y : N) : En →L[ℝ] En := mfderiv I I d y
    let A (x : M) : En →L[ℝ] En := mfderiv I I a x
    have he : D (a p) = U₀.symm.toContinuousLinearMap := (congrArg D hp).trans hD
    have he' : A p = U₀.toContinuousLinearMap := hL
    change D (a p) (A p v) = v
    exact (congrArg₂ (fun (f : En →L[ℝ] En) (w : En) => f w)
      he (DFunLike.congr_fun he' v)).trans (U₀.symm_apply_apply v)
  exact fun x => h (mem_univ x)

end Paper.Cross
end AncientKRF
end

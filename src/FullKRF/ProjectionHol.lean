import FullKRF.ProjectionTuple

/-! # The inverse of a holomorphic product parametrization is holomorphic in each variable -/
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

universe v
open CompactBlock
variable {C : CompactBlock.{u}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type v} [TopologicalSpace Y] [ChartedSpace E Y] {I : ModelWithCorners ℝ E E}
    {d : ℕ} {Z : Type u} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin d)) Z]
    [IsManifold (𝓡 d) ∞ Z] [IsManifold I ∞ Y]
omit [SigmaCompactSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M]
  [IsManifold (𝓡 d) ∞ Z] [IsManifold I ∞ Y]

theorem product_components (e : (C.X × Y) ≃ₘ⟮(𝓡 C.d).prod I,𝓡 n⟯ M)
    (K : ∀ y : Y, TangentSpace I y → TangentSpace I y)
    (h : ∀ p (v : TangentSpace ((𝓡 C.d).prod I) p),
      mfderiv ((𝓡 C.d).prod I) (𝓡 n) e p (C.J p.1 v.1,K p.2 v.2) =
        J (e p) (mfderiv ((𝓡 C.d).prod I) (𝓡 n) e p v))
    {U : TangentJ (𝓡 d) Z} {f : Z → M} (hf : ContMDiff (𝓡 d) (𝓡 n) ∞ f)
    (hj : ∀ x v, mfderiv (𝓡 d) (𝓡 n) f x (U x v) = J (f x) (mfderiv (𝓡 d) (𝓡 n) f x v))
    (x : Z) (v : TangentSpace (𝓡 d) x) :
    let a := fun z => (e.symm (f z)).1
    let b := fun z => (e.symm (f z)).2
    mfderiv (𝓡 d) (𝓡 C.d) a x (U x v) = C.J (a x) (mfderiv (𝓡 d) (𝓡 C.d) a x v) ∧
    mfderiv (𝓡 d) I b x (U x v) = K (b x) (mfderiv (𝓡 d) I b x v) := by
  let R := (𝓡 C.d).prod I
  let g := e.symm ∘ f
  have hg : MDifferentiableAt (𝓡 d) R g x :=
    (e.symm.contMDiff.comp hf).mdifferentiableAt (by simp)
  have he (w : TangentSpace (𝓡 d) x) :
      mfderiv R (𝓡 n) e (g x) (mfderiv (𝓡 d) R g x w) = mfderiv (𝓡 d) (𝓡 n) f x w := by
    rw [← mfderiv_comp_apply x (e.contMDiff.mdifferentiableAt (by simp)) hg,
      show ⇑e ∘ g = f from funext fun _ => e.apply_symm_apply _]
  have hh : mfderiv (𝓡 d) R g x (U x v) =
      (C.J (g x).1 (mfderiv (𝓡 d) R g x v).1,K (g x).2 (mfderiv (𝓡 d) R g x v).2) := by
    apply (e.mfderivToContinuousLinearEquiv (by simp) (g x)).injective
    change mfderiv R (𝓡 n) e (g x) _ = mfderiv R (𝓡 n) e (g x) _
    rw [he,h,he,hj,show e (g x) = f x from e.apply_symm_apply _]
  change mfderiv (𝓡 d) (𝓡 C.d) (Prod.fst ∘ g) x (U x v) =
    C.J (g x).1 (mfderiv (𝓡 d) (𝓡 C.d) (Prod.fst ∘ g) x v) ∧
    mfderiv (𝓡 d) I (Prod.snd ∘ g) x (U x v) =
    K (g x).2 (mfderiv (𝓡 d) I (Prod.snd ∘ g) x v)
  rw [mfderiv_comp x mdifferentiableAt_fst hg,mfderiv_comp x mdifferentiableAt_snd hg,
    mfderiv_fst,mfderiv_snd]
  exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩

end Paper
end AncientKRF
end

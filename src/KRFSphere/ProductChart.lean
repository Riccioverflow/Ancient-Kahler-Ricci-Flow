import KRFSphere.FrameComparison
import KRFSphere.FrameOverlap

/-! # A rational product factor produces two bounded product charts -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Calculus.MapConvergence

namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {J : TangentJ 𝓘(ℝ,E) M} {V : ℕ → TangentJ 𝓘(ℝ,E) M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
local notation "I₁" => 𝓘(ℝ,E)
local notation "I₃" => 𝓘(ℝ,Space F)
variable {A A' : Space F → M}
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {X : Type*} [TopologicalSpace X] [ChartedSpace Z X] [IsManifold 𝓘(ℝ,Z) ∞ X]
  {B : TangentJ 𝓘(ℝ,Z) X} {q : SmoothRiemannianMetric 𝓘(ℝ,Z) X}
local notation "I₅" => 𝓘(ℝ,Z)

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace D Y] [IsManifold 𝓘(ℝ,D) ∞ Y]
  [T2Space Y] [SigmaCompactSpace Y] {g : SmoothRiemannianMetric 𝓘(ℝ,D) Y}
  {U : TangentJ 𝓘(ℝ,D) Y}
local notation "I₂" => 𝓘(ℝ,D)


variable [FiniteDimensional ℝ F]
local notation "I₀" => 𝓘(ℝ,ℂ)
local notation "I₆" => ModelWithCorners.prod I₂ 𝓘(ℝ,F)


omit [SigmaCompactSpace Y] [T2Space Y] in
theorem of_product [CompactSpace Y]
    (e : (Y × F) ≃ₘ⟮I₆,I₁⟯ M) (hk : IsKahler g U)
    (he : ∀ (x : Y × F) (v : TangentSpace I₆ x),
      mfderiv I₆ I₁ e x (U x.1 v.1,Complex.I • (v.2 : F)) =
        J (e x) (mfderiv I₆ I₁ e x v))
    {a : ℂ → Y} (ha : Holomorphic U a) (hd : ∀ z, IsLocalDiffeomorphAt I₀ I₂ ∞ a z) :
    ProductChart J (fun r : Space F => e (a r.1,r.2)) := by
  let j (r : Space F) := (a r.1,r.2)
  let A := e ∘ j
  have hf : ContMDiff I₃ I₀ ∞ (@Prod.fst ℂ F) := contDiff_fst.contMDiff
  have hs : ContMDiff I₃ 𝓘(ℝ,F) ∞ (@Prod.snd ℂ F) := contDiff_snd.contMDiff
  have hj : ContMDiff I₃ I₆ ∞ j := (ha.smooth.comp hf).prodMk hs
  have hA : ContMDiff I₃ I₁ ∞ A := e.contMDiff.comp hj
  have hder (x v : Space F) : mfderiv I₃ I₁ A x v =
      mfderiv I₆ I₁ e (j x) (mfderiv I₀ I₂ a x.1 v.1,v.2) := by
    have df := hf.mdifferentiableAt (x := x) (by decide)
    have ds := hs.mdifferentiableAt (x := x) (by decide)
    have da := ha.smooth.mdifferentiableAt (x := x.1) (by decide)
    have dj : mfderiv I₃ I₆ j x v = (mfderiv I₀ I₂ a x.1 v.1,v.2) := by
      change mfderiv I₃ I₆ (fun r => ((a ∘ Prod.fst) r,r.2)) x v = _
      rw [mfderiv_prodMk (da.comp x df) ds,mfderiv_comp x da df,
        mfderiv_eq_fderiv,mfderiv_eq_fderiv,
        (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).fderiv,
        (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).fderiv]
      rfl
    unfold A
    rw [mfderiv_comp_apply x (e.contMDiff.mdifferentiableAt (by decide))
      (hj.mdifferentiableAt (by decide)),dj]
  change ProductChart J A
  refine ⟨?_,?_,?_⟩
  · intro x
    have h₁ : ℂ ≃L[ℝ] D := (hd x.1).mfderivToContinuousLinearEquiv (by decide)
    have h₂ : (D × F) ≃L[ℝ] E := e.mfderivToContinuousLinearEquiv (by decide) (j x)
    apply DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_injective_mfderiv
      hA.contMDiffOn isOpen_univ (mem_univ x)
      ((h₁.prodCongr (ContinuousLinearEquiv.refl ℝ F)).trans h₂).toLinearEquiv.finrank_eq
    intro v w hv
    rw [hder,hder] at hv
    have heq := (e.mfderivToContinuousLinearEquiv (by decide) (j x)).injective hv
    exact Prod.ext (((hd x.1).mfderivToContinuousLinearEquiv (by decide)).injective
      (congrArg Prod.fst heq)) (congrArg (@Prod.snd D F) heq)
  · intro x v
    rw [hder,hder]
    refine Eq.trans ?_ (he (j x) (mfderiv I₀ I₂ a x.1 v.1,v.2))
    change mfderiv I₆ I₁ e (j x)
      (mfderiv I₀ I₂ a x.1 (Complex.I * v.1),Complex.I • v.2) = _
    rw [mul_comm,Surface.complex_linear hk ha]
  let : ProperSpace F := FiniteDimensional.proper ℝ _
  let K : Set (Y × F) := univ ×ˢ Metric.closedBall 0 2
  have hc : IsCompact K := isCompact_univ.prod (isCompact_closedBall _ _)
  exact ⟨e '' K,hc.image e.contMDiff.continuous,fun x hx =>
    ⟨j x,⟨mem_univ _,Metric.ball_subset_closedBall hx.2⟩,rfl⟩⟩

end AncientKRF.Sphere.Dolbeault
end

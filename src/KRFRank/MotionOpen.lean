import KRFRank.HolomorphicMotion

/-! # Surjectivity of the velocity map is open -/
noncomputable section
open Bundle Manifold Filter Set Function
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection

namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] InnerProductSpace.complexToReal
variable {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {J : TangentJ 𝓘(ℝ,E) M} {V : ℕ → TangentJ 𝓘(ℝ,E) M}
  {Φ Ψ : Space F → M} {x : Space F} {a : M}
local notation "I₁" => 𝓘(ℝ,E)
local notation "I₃" => 𝓘(ℝ,Space F)
open DifferentialGeometry.Analysis.Calculus.MapConvergence

variable {G W : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {X : Type*} [TopologicalSpace X] [ChartedSpace Z X] {B : TangentJ 𝓘(ℝ,Z) X}
local notation "I₄" => 𝓘(ℝ,Space W)
local notation "I₅" => 𝓘(ℝ,Z)
local notation "I₆" => ModelWithCorners.prod I₁ 𝓘(ℝ,G)


local notation "I₂" => 𝓘(ℝ,ℂ)
local notation "I₇" => ModelWithCorners.prod I₁ 𝓘(ℝ,F)
local notation "I₈" => ModelWithCorners.prod I₁ 𝓘(ℝ,W)
variable {A : M × F → M} {D : M × G → M} {c : ℂ → M}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem Motion.open_velocities [CompleteSpace E] [CompleteSpace F] (h : Motion J A) :
    IsOpen {p | Surjective (velocities (E := E) A p)} := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  let C := extChartAt I₁ p
  let s : M → E × F := fun x => (C x,0)
  let U : E × F → M × F := fun q => (C.symm q.1,q.2)
  let f := C ∘ A ∘ U
  let T (x : M) := (fderiv ℝ f (s x)).comp (ContinuousLinearMap.inr ℝ E F)
  have hs : ContinuousAt s p := (continuousAt_extChartAt p).prodMk continuousAt_const
  have hu : ContMDiffAt I₁ I₁ ∞ C.symm (C p) := by
    have hh := contMDiffWithinAt_extChartAt_symm_range_self (I := I₁) (n := ∞) p
    exact hh.contMDiffAt (by simp)
  have hd : ContMDiffAt 𝓘(ℝ,E × F) I₇ ∞ U (s p) :=
    (hu.comp (s p) (ContinuousLinearMap.fst ℝ E F).contDiff.contMDiff.contMDiffAt).prodMk
      (ContinuousLinearMap.snd ℝ E F).contDiff.contMDiff.contMDiffAt
  have ha : A (U (s p)) = p := by
    change A ((extChartAt I₁ p).symm ((extChartAt I₁ p) p),0) = p
    rw [extChartAt_to_inv,h.initial]
  have hc : ContMDiffAt I₁ I₁ ∞ C (A (U (s p))) := by
    rw [ha]
    exact contMDiffAt_extChartAt
  have hf : ContDiffAt ℝ ∞ f (s p) := (hc.comp (s p) ((h.regular _).comp (s p) hd)).contDiffAt
  have ht : ContinuousAt T p :=
    ((hf.fderiv_right (m := ∞) (by simp)).continuousAt.comp hs).clm_comp continuousAt_const
  have hl : ∀ᶠ x in 𝓝 p, Surjective (T x) ↔ Surjective (velocities (E := E) A x) := by
    have hh := (hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide)
    filter_upwards [(isOpen_extChartAt_source (I := I₁) p).mem_nhds (mem_extChartAt_source p),
      hs.eventually hh] with x hx hd
    let b := fun w : F => (C x,w)
    let i := fun w : F => (x,id w)
    have db : HasFDerivAt b (ContinuousLinearMap.inr ℝ E F) 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) (C x) (0 : F)).prodMk (hasFDerivAt_id _)
    have di : MDifferentiableAt 𝓘(ℝ,F) I₇ i 0 :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have da := h.regular.mdifferentiable (by decide) (i 0)
    have hc' : A (i 0) ∈ chartLeviCivitaGoodSet (I := I₁) p := by
      rw [chartLeviCivitaGoodSet_eq_extChartAt_source,show A (i 0) = x from h.initial x]
      exact hx
    let L : E →L[ℝ] E := trivToE I₁ p (A (i 0))
    let R : E →L[ℝ] E := trivFromE I₁ p (A (i 0))
    have hu : LeftInverse R L := Parallel.from_to hc'
    have hv : RightInverse R L := Parallel.to_from hc'
    have he : f ∘ b = C ∘ (A ∘ i) := by
      funext w
      change C (A (C.symm (C x),w)) = C (A (x,w))
      rw [C.left_inv hx]
    have eq : T x = L.comp (velocities (E := E) A x) := by
      have hr : HasFDerivAt (f ∘ b) (T x) 0 := (hd.differentiableAt (by decide)).hasFDerivAt.comp 0 db
      rw [he] at hr
      refine hr.fderiv.symm.trans (ContinuousLinearMap.ext fun w => ?_)
      rw [← trivToE_mfderiv_eq_fderiv (da.comp 0 di) (chartLeviCivitaGoodSet_mem_chartAt_source hc') w,
        mfderiv_comp 0 da di]
      unfold i
      rw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id,mfderiv_const,mfderiv_id]
      rfl
    rw [eq]
    constructor
    · intro hh u
      obtain ⟨w,hw⟩ := hh (L u)
      exact ⟨w,hu.injective hw⟩
    exact fun hh => hv.surjective.comp hh
  have hT := (hl.self_of_nhds).mpr hp
  filter_upwards [hl,ht.eventually (surjective_near hT)] with x he hh
  exact he.mp hh


end AncientKRF.Sphere.Dolbeault
end

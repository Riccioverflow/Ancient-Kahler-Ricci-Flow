import KRFRank.Coordinate
import KRFRank.Action

/-! # Collect the line and the old Euclidean coordinates into one factor -/
noncomputable section
open Manifold Bundle
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry

namespace AncientKRF.Product
open Whole Descent
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {k : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

local notation "R" => 𝓘(ℝ,ℝ)
local notation "C" k => 𝓘(ℝ,CSpace k)

def gather (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (k : ℕ) : (M × CSpace (k+1)) ≃ₘ⟮I.prod (C (k+1)),((I.prod (C k)).prod R).prod R⟯
      (((M × CSpace k) × ℝ) × ℝ) where
  toFun x := (((x.1,(unpair k x.2).1.1),(unpair k x.2).1.2),(unpair k x.2).2)
  invFun x := (x.1.1.1,(unpair k).symm ((x.1.1.2,x.1.2),x.2))
  left_inv := by intro x; simp
  right_inv := by intro x; simp
  contMDiff_toFun := by
    have h : ContMDiff (I.prod (C (k+1))) (((C k).prod R).prod R) ∞
        (fun x : M × CSpace (k+1) => unpair k x.2) := by
      erw [← modelWithCornersSelf_prod,← modelWithCornersSelf_prod,
        chartedSpaceSelf_prod,chartedSpaceSelf_prod]
      exact (unpair k).contDiff.contMDiff.comp contMDiff_snd
    exact ((contMDiff_fst.prodMk h.fst.fst).prodMk h.fst.snd).prodMk h.snd
  contMDiff_invFun := by
    let A := ((I.prod (C k)).prod R).prod R
    have h : ContMDiff A (((C k).prod R).prod R) ∞
        (fun x : ((M × CSpace k) × ℝ) × ℝ => ((x.1.1.2,x.1.2),x.2)) :=
      (((contMDiff_snd.comp contMDiff_fst).comp contMDiff_fst).prodMk
        (contMDiff_snd.comp contMDiff_fst)).prodMk contMDiff_snd
    erw [← modelWithCornersSelf_prod,← modelWithCornersSelf_prod,
        chartedSpaceSelf_prod,chartedSpaceSelf_prod] at h
    exact ((contMDiff_fst.comp contMDiff_fst).comp contMDiff_fst).prodMk
      ((unpair k).symm.contDiff.contMDiff.comp h)

theorem gather_deriv (x : M × CSpace (k+1)) (v : TangentSpace (I.prod (C (k+1))) x) :
    mfderiv (I.prod (C (k+1))) (((I.prod (C k)).prod R).prod R) (gather I M k) x v =
      (((v.1,(unpair k v.2).1.1),(unpair k v.2).1.2),(unpair k v.2).2) := by
  let A := I.prod (C (k+1))
  let T := (unpair k).toContinuousLinearMap
  let B := (ContinuousLinearMap.fst ℝ (CSpace k × ℝ) ℝ).comp T
  let D := (ContinuousLinearMap.fst ℝ (CSpace k) ℝ).comp B
  let L := (ContinuousLinearMap.snd ℝ (CSpace k) ℝ).comp B
  let U := (ContinuousLinearMap.snd ℝ (CSpace k × ℝ) ℝ).comp T
  have df : MDifferentiableAt A I Prod.fst x := mdifferentiableAt_fst
  have ds : MDifferentiableAt A (C (k+1)) Prod.snd x := mdifferentiableAt_snd
  have dD := D.differentiableAt.mdifferentiableAt (x := x.2)
  have dL := L.differentiableAt.mdifferentiableAt (x := x.2)
  have dU := U.differentiableAt.mdifferentiableAt (x := x.2)
  change mfderiv A (((I.prod (C k)).prod R).prod R)
    (fun p => (((p.1,(D ∘ Prod.snd) p),(L ∘ Prod.snd) p),(U ∘ Prod.snd) p)) x v = _
  rw [mfderiv_prodMk ((df.prodMk (dD.comp x ds)).prodMk (dL.comp x ds)) (dU.comp x ds),
    mfderiv_prodMk (df.prodMk (dD.comp x ds)) (dL.comp x ds),mfderiv_prodMk df (dD.comp x ds),
    mfderiv_fst,mfderiv_comp x dD ds,mfderiv_comp x dL ds,mfderiv_comp x dU ds,mfderiv_snd,
    mfderiv_eq_fderiv,mfderiv_eq_fderiv,mfderiv_eq_fderiv,D.fderiv,L.fderiv,U.fderiv]
  rfl

end AncientKRF.Product
end

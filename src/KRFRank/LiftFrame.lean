import KRFRank.VerticalLift

/-! # Naturality and smooth coefficients of the vertical lift -/
noncomputable section
open Bundle Manifold Filter Set Function
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection

namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] InnerProductSpace.complexToReal
variable {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
  {A : Space F →L[ℝ] E} {J B : E →L[ℝ] E}


def liftData (A : Space F →L[ℝ] E) : (Space F →L[ℝ] E) × (E →L[ℝ] Space F) :=
  (A, rightLift A)

def liftEval (t : ((Space F →L[ℝ] E) × (E →L[ℝ] Space F)) × (E →L[ℝ] E)) : Operator F :=
  standard + t.1.2.comp (t.2.comp t.1.1 - t.1.1.comp standard)

omit [CompleteSpace E] [CompleteSpace F] [FiniteDimensional ℝ E] in
theorem liftEval_smooth : ContDiff ℝ ∞ (liftEval (E := E) (F := F)) :=
  contDiff_const.add (contDiff_fst.snd.clm_comp
    ((contDiff_snd.clm_comp contDiff_fst.fst).sub (contDiff_fst.fst.clm_comp contDiff_const)))

theorem liftData_smooth (h : Surjective (vert A)) : ContDiffAt ℝ ∞ liftData A := by
  have hd : ContDiffAt ℝ ∞ vert A := contDiffAt_id.clm_comp contDiffAt_const
  exact contDiffAt_id.prodMk (contDiffAt_const.clm_comp ((orthRight_smooth h).comp A hd))

theorem lift_target_change {L : E →L[ℝ] E} (h : Surjective (vert A)) (hl : Bijective L)
    (hb : ∀ v, B (L v) = L (J v)) : liftStructure (L.comp A) B = liftStructure A J := by
  apply ContinuousLinearMap.ext
  intro v
  rw [liftStructure_apply,liftStructure_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,hb,← map_sub]
  exact congrArg (fun y => standard v + ((0:ℂ),y))
    (orthRight_change h hl (J (A v) - A (standard v)))

omit [FiniteDimensional ℝ E] in
theorem lift_source_change {A' : Space F →L[ℝ] E} {a : ℂ}
    (h : ∀ v, A (changeFrame a v) = A' v) (v : Space F) :
    liftStructure A B (changeFrame a v) = changeFrame a (liftStructure A' B v) := by
  have hu : vert A = vert A' := by
    apply ContinuousLinearMap.ext
    intro w
    have he := h (0,w)
    rw [changeFrame,mul_zero] at he
    exact he
  have hI : standard (changeFrame a v) = changeFrame a (standard v) := by
    apply Prod.ext
    · change Complex.I * (a*v.1) = a * (Complex.I*v.1)
      ring
    rfl
  rw [liftStructure_apply,liftStructure_apply,hI,h,h,rightLift,rightLift,hu]
  apply Prod.ext
  · change a*(standard v).1 + 0 = a*((standard v).1+0)
    rw [add_zero,add_zero]
  rfl

end AncientKRF.Sphere.Dolbeault
end

import KRFRank.OrthRight
import KRFRank.ProjectedGraph

/-! # Lifting a complex structure through a holomorphic submersion -/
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


/-- Parameter derivative, with the sphere coordinate held fixed. -/
def vert (A : Space F →L[ℝ] E) : F →L[ℝ] E :=
  A.comp (ContinuousLinearMap.inr ℝ ℂ F)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [CompleteSpace F] in
theorem vert_apply (A : Space F →L[ℝ] E) (w : F) : vert A w = A (0,w) := rfl

theorem orthRight_complex (h : Surjective (vert A))
    (ha : ∀ v, A (standard v) = J (A v)) (u : E) :
    orthRight (vert A) (J u) = Complex.I • orthRight (vert A) u := by
  have hi (x : F) : vert A (Complex.I • x) = J (vert A x) := by
    have he : standard ((0:ℂ),x) = (0,Complex.I • x) := by
      change (Complex.I • (0:ℂ),Complex.I • x) = _
      rw [smul_zero]
    rw [vert_apply,← he,ha]
    rfl
  refine orthRight_unique h _ (by rw [hi,orthRight_apply h]) ?_
  intro w hw
  let x := orthRight (vert A) u
  have he := orthRight_inner u (Complex.I • w) (by rw [hi,hw,map_zero] : vert A (Complex.I • w) = 0)
  have hz : ⟪x + w,Complex.I • (x + w)⟫ = 0 := real_inner_I_smul_self ℂ _
  rw [smul_add,inner_add_left,inner_add_right,inner_add_right,
    show ⟪x,Complex.I • x⟫ = 0 from real_inner_I_smul_self ℂ _,
    show ⟪w,Complex.I • w⟫ = 0 from real_inner_I_smul_self ℂ _,
    show ⟪x,Complex.I • w⟫ = 0 from he,zero_add,zero_add,add_zero] at hz
  exact (real_inner_comm _ _).trans hz

def rightLift (A : Space F →L[ℝ] E) : E →L[ℝ] Space F :=
  (ContinuousLinearMap.inr ℝ ℂ F).comp (orthRight (vert A))

def liftStructure (A : Space F →L[ℝ] E) (B : E →L[ℝ] E) : Operator F :=
  standard + (rightLift A).comp (B.comp A - A.comp standard)

theorem rightLift_apply (h : Surjective (vert A)) (x : E) : A (rightLift A x) = x :=
  orthRight_apply h x

theorem rightLift_complex (h : Surjective (vert A))
    (ha : ∀ v, A (standard v) = J (A v)) (u : E) :
    rightLift A (J u) = standard (rightLift A u) := by
  change ((0:ℂ),orthRight (vert A) (J u)) = (Complex.I • (0:ℂ),Complex.I • orthRight (vert A) u)
  rw [orthRight_complex h ha,smul_zero]

omit [FiniteDimensional ℝ E] in
theorem liftStructure_apply (v : Space F) :
    liftStructure A B v = standard v + rightLift A (B (A v) - A (standard v)) := rfl

theorem liftStructure_projects (h : Surjective (vert A)) (v : Space F) :
    A (liftStructure A B v) = B (A v) := by
  rw [liftStructure_apply,map_add,rightLift_apply h,add_sub_cancel]

omit [FiniteDimensional ℝ E] in
theorem liftStructure_base (ha : ∀ v, A (standard v) = J (A v)) :
    liftStructure A J = standard := by
  apply ContinuousLinearMap.ext
  intro v
  rw [liftStructure_apply,ha,sub_self,map_zero,add_zero]

theorem liftStructure_square (h : Surjective (vert A))
    (ha : ∀ v, A (standard v) = J (A v)) (hb : ∀ u, B (B u) = -u) (v : Space F) :
    liftStructure A B (liftStructure A B v) = -v := by
  have hs : standard (standard v) = -v := by
    change Complex.I • Complex.I • v = -v
    rw [smul_smul,Complex.I_mul_I,neg_one_smul]
  rw [liftStructure_apply,ha,liftStructure_projects h,hb,liftStructure_apply,map_add,hs,
    ← rightLift_complex h ha,add_assoc,← map_add,J.map_sub,← ha,hs,map_neg,
    show J (B (A v)) - -A v + (-A v - J (B (A v))) = 0 by abel,map_zero,add_zero]

end AncientKRF.Sphere.Dolbeault
end

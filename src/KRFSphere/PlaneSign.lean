import KRFSphere.CurveMax

/-! # Testing the orientation of an invariant real plane by a single covector -/
noncomputable section
open Bundle Manifold Set ContinuousAlternatingMap Function Filter FiberBundle
open scoped Topology Manifold ContDiff Bundle
open DifferentialGeometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative exteriorDerivative_apply
  exteriorDerivative_localRepresentation localRep_contDiffOn)
namespace AncientKRF.Sphere.Calculus
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₁" => 𝓘(ℝ,E)
local notation "I₀" => 𝓘(ℝ,ℂ)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

variable {u : ℂ → M} {p : ℂ} {r : M → ℝ}


section Plane
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Pull back L ∧ (-L ∘ J) to the ordered pair (1,w). -/
def test (D : ℂ →ₗ[ℝ] V) (J : V →ₗ[ℝ] V) (w : ℂ) (L : V →ₗ[ℝ] ℝ) : ℝ :=
  L (D 1) * -L (J (D w)) - L (D w) * -L (J (D 1))

variable {D : ℂ →ₗ[ℝ] V} {K : V →ₗ[ℝ] V} {t w : ℂ} {L : V →ₗ[ℝ] ℝ}

theorem test_im (D : ℂ →ₗ[ℝ] V) (K : V →ₗ[ℝ] V) (w : ℂ) (L : V →ₗ[ℝ] ℝ) :
    test D K w L = w.im * test D K Complex.I L := by
  have e : w = w.re • (1:ℂ) + w.im • Complex.I := by simp [Complex.real_smul]
  conv_lhs => rw [e]
  simp only [test,map_add,map_smul,smul_eq_mul]
  ring

theorem test_sq (hs : ∀ v, K (K v) = -v) (ht : D t = K (D 1)) (L : V →ₗ[ℝ] ℝ) :
    test D K t L = (L (D 1))^2 + (L (K (D 1)))^2 := by
  rw [test,ht,hs,map_neg]
  ring

theorem test_nonneg (hs : ∀ v, K (K v) = -v) (ht : D t = K (D 1))
    (hl : 0 < test D K w L) (R : V →ₗ[ℝ] ℝ) : 0 ≤ test D K w R := by
  have hp : 0 < test D K t L := by
    rw [test_sq hs ht]
    by_cases h : L (D 1) = 0
    · have h' : L (K (D 1)) ≠ 0 := by
        intro hh
        simp [test,h,hh] at hl
      positivity
    positivity
  have hn : 0 ≤ test D K t R := by rw [test_sq hs ht]; positivity
  apply nonneg_of_mul_nonneg_right _ hp
  have h : test D K w R * test D K t L = test D K t R * test D K w L := by
    rw [test_im D K w R,test_im D K t L,test_im D K t R,test_im D K w L]
    ring
  rw [mul_comm,h]
  exact mul_nonneg hn hl.le

end Plane

end AncientKRF.Sphere.Calculus
end

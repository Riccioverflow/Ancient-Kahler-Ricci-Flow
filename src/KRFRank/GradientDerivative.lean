import KRFRank.GradientComponents
import KRFRank.WeightKernel
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Injective

/-! # Invertibility and diagonal derivative of the gradient components -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open EntropyRigidity TwoPlanes

local notation "Eu" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓡 4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {J : TangentJ (𝓡 4) M}
  {f : C^∞⟮𝓡 4,M;ℝ⟯} {p : M} {a b : ℝ}
  {e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)}

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {U : Set M} {Z : Fin 4 → ∀ x : M, TangentSpace (𝓡 4) x}

theorem AdaptedFrame.components_local (h : AdaptedFrame g p e U Z)
    (hw : WeightFrame g p e a b) (hs : gradientRicciSoliton g f 1)
    (hp : gradFun g f p = 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsLocalDiffeomorphAt I₄ I₄ ∞ (components g f Z) p := by
  apply DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_injective_mfderiv
    (h.components_smooth f) h.opened h.point rfl
  refine (injective_iff_map_eq_zero _).mpr (fun v hv => ?_)
  apply hw.zero_iff.mpr ⟨ha,hb⟩ v
  have hz (i : Fin 4) : hessFun g f p v (e i) = 0 := by
    rw [← h.component_deriv hp,hv]
    exact map_zero _
  have hz' (w : TangentSpace I₄ p) : hessFun g f p v w = 0 := by
    rw [← e.sum_repr w]
    simp only [map_sum,map_smul,smul_eq_mul,hz,mul_zero,Finset.sum_const_zero]
  apply inner_ext_at g p
  intro w
  rw [inner_ricciSharp,map_smul,smul_apply,smul_eq_mul,sub_zero]
  simpa only [hz',add_zero] using hs p v w

def rate (a b : ℝ) (i : Fin 4) := if i.val < 2 then a else b

theorem AdaptedFrame.eigen_derivative (h : AdaptedFrame g p e U Z)
    (hw : WeightFrame g p e a b) (hs : gradientRicciSoliton g f 1)
    (hp : gradFun g f p = 0) (i : Fin 4) :
    (mfderiv I₄ I₄ (components g f Z) p (e i) : Eu) =
      rate a b i • EuclideanSpace.single i (1 : ℝ) := by
  apply PiLp.ext
  intro j
  change (EuclideanSpace.proj j : Eu →L[ℝ] ℝ) (mfderiv I₄ I₄ (components g f Z) p (e i)) =
    (rate a b i • EuclideanSpace.single i (1 : ℝ)) j
  rw [h.component_deriv hp]
  have hd := hs p (e i) (e j)
  rw [← inner_ricciSharp,hw.eigen,map_smul,smul_apply,smul_eq_mul,hw.orth] at hd
  rw [PiLp.smul_apply,smul_eq_mul,PiLp.single_apply]
  unfold rate
  by_cases hij : i = j
  · subst j
    simp only [ite_true] at hd ⊢
    linarith only [hd]
  simp only [hij,ite_false,mul_zero,zero_add] at hd
  simpa [hij,Ne.symm hij] using hd

end AncientKRF.Soliton
end

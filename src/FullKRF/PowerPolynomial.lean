import FullKRF.PowerVariation
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SInnerLeibniz

/-! # Smoothness and real directional derivatives of the alternating polynomial -/
noncomputable section
open Equiv Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Coordinates.MetricCompatibility (mvfderiv_finset_sum_real)

namespace AncientKRF
namespace Paper
namespace FormPower
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {l : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

def summand (A : Slot l → Slot l → ℝ) (σ : Perm (Slot l)) :=
  ((Perm.sign σ : ℤ) : ℝ) * ∏ i, A (σ (i,false)) (σ (i,true))

def polynomial (A : Slot l → Slot l → ℝ) :=
  ((2:ℝ)^l * (Nat.factorial l : ℝ))⁻¹ * ∑ σ, summand A σ

theorem polynomial_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : Slot l → V) :
    polynomial (fun i j => Ω (u i) (u j)) = power Ω l u :=
  (power_eval Ω u).symm

variable {A : M → Slot l → Slot l → ℝ} {x : M}

theorem pairs_smooth (h : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ (fun z => A z i j)) (σ : Perm (Slot l)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun z => ∏ i, A z (σ (i,false)) (σ (i,true))) := by
  exact contMDiff_finsetProd (f := fun i z => A z (σ (i,false)) (σ (i,true))) (fun _ _ => h _ _)

theorem summand_smooth (h : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ (fun z => A z i j)) (σ : Perm (Slot l)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun z => summand (A z) σ) :=
  contMDiff_const.mul (pairs_smooth h σ)

theorem sum_smooth (h : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ (fun z => A z i j)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun z => ∑ σ, summand (A z) σ) :=
  contMDiff_finsetSum (f := fun σ z => summand (A z) σ) (fun σ _ => summand_smooth h σ)

theorem polynomial_smooth (h : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ (fun z => A z i j)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun z => polynomial (A z)) :=
  contMDiff_const.mul (sum_smooth h)

theorem summand_deriv (h : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ (fun z => A z i j))
    (σ : Perm (Slot l)) (v : TangentSpace I x) :
    mvfderiv (I := I) (fun z => summand (A z) σ) x v =
      ((Perm.sign σ : ℤ) : ℝ) *
        firstTerm (A x) (fun i j => mvfderiv (I := I) (fun z => A z i j) x v) σ := by
  refine (mvfderiv_const_mul_apply _ v ((pairs_smooth h σ).mdifferentiable (by simp) x)).trans ?_
  exact congrArg (_ * ·) (mvfderiv_finset_prod_real Finset.univ
    (fun i z => A z (σ (i,false)) (σ (i,true))) v (fun _ _ => (h _ _).mdifferentiable (by simp) x))

theorem polynomial_deriv (h : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ (fun z => A z i j))
    (v : TangentSpace I x) :
    mvfderiv (I := I) (fun z => polynomial (A z)) x v =
      ((2:ℝ)^l * (Nat.factorial l : ℝ))⁻¹ *
        ∑ σ, ((Perm.sign σ : ℤ) : ℝ) *
          firstTerm (A x) (fun i j => mvfderiv (I := I) (fun z => A z i j) x v) σ := by
  refine (mvfderiv_const_mul_apply _ v ((sum_smooth h).mdifferentiable (by simp) x)).trans ?_
  congr 1
  have ha := mvfderiv_finset_sum_real Finset.univ (fun σ z => summand (A z) σ) v
    (fun σ _ => (summand_smooth h σ).mdifferentiable (by simp) x)
  simp only [show (∑ σ, fun z => summand (A z) σ) = (fun z => ∑ σ, summand (A z) σ)
    from funext fun z => Finset.sum_apply z _ _,summand_deriv h] at ha
  exact ha

end FormPower

end Paper
end AncientKRF
end

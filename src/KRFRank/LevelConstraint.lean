import KRFRank.CriticalSums

/-! # Critical level constraints from the first three tests -/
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
variable {D : PartialDiffeomorph (𝓡 4) (𝓡 4) (EuclideanSpace ℝ (Fin 4)) M ∞}

open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Analysis.Integration.Measure
open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I₄ M
variable {φ : ℝ → ℝ}

variable [CompactSpace M]

variable {S : Finset M}

variable [ConnectedSpace M]

theorem IsCriticalList.square_positive (h : IsCriticalList g f S)
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x) :
    0 < criticalSum g f S 2 := by
  let : IsFiniteMeasure (μg g) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : (μg g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hp : 0 < (∫ _ : M, (2:ℝ) ∂μg g) :=
    integral_pos_of_integrable_nonneg_ne_zero (x := Classical.arbitrary M)
      continuous_const (integrable_const _) (fun _ => by norm_num) (by norm_num)
  have he := residue_sum hs hn hk hb (φ := fun x => (x-2)^2) (by fun_prop) S h.1
    (fun x hx _ => h.2 x hx)
  have h₁ : deriv (fun x : ℝ => (x-2)^2) = fun x => 2*(x-2) := by
    funext x
    refine (((hasDerivAt_id' x).sub_const 2).pow 2).deriv.trans ?_
    ring
  have h₂ : deriv (fun x : ℝ => 2*(x-2)) = fun _ => 2 := by
    funext x
    refine (((hasDerivAt_id' x).sub_const 2).const_mul 2).deriv.trans ?_
    ring
  rw [h₁,h₂] at he
  have hq : (∫ _ : M, (2:ℝ) ∂μg g) = (residueMass * 8) * criticalSum g f S 2 := by
    rw [he,criticalSum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [residue]; ring
  rw [hq] at hp
  exact pos_of_mul_pos_right hp (by have := residueMass_pos; positivity)

theorem IsCriticalList.cubic_positive (h : IsCriticalList g f S)
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x) (hf : ∃ x y, f x ≠ f y) :
    0 < criticalSum g f S 3 := by
  have hm := first_moment_pos hs hn hf
  rw [finrank_euclideanSpace_fin] at hm
  norm_num at hm
  rw [h.cubic_test hs hn hk hb] at hm
  exact pos_of_mul_pos_right hm (by have := residueMass_pos; positivity)

theorem IsCriticalList.cubic_obstruction (h : IsCriticalList g f S)
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x) (hf : ∃ x y, f x ≠ f y)
    (c d : ℝ) :
    ∃ x ∈ S, (f x - 2)^3 ≠ c * (f x - 2) + d := by
  by_contra! he
  have hq : criticalSum g f S 3 = c * criticalSum g f S 1 + d * criticalSum g f S 0 := by
    unfold criticalSum
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rw [he x hx,pow_one,pow_zero]
    ring
  rw [h.linear_test hs hn hk hb,h.constant_test hs hn hk hb,mul_zero,mul_zero,add_zero] at hq
  exact (h.cubic_positive hs hn hk hb hf).ne' hq

theorem IsCriticalList.three_levels (h : IsCriticalList g f S)
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x) (hf : ∃ x y, f x ≠ f y)
    {r s t : ℝ} (ht : ∀ x ∈ S, f x = r ∨ f x = s ∨ f x = t) :
    6 < r + s + t := by
  have hq : criticalSum g f S 3 =
      (r+s+t-6) * criticalSum g f S 2 +
      (-(r-2)*(s-2)-(r-2)*(t-2)-(s-2)*(t-2)) * criticalSum g f S 1 +
      ((r-2)*(s-2)*(t-2)) * criticalSum g f S 0 := by
    unfold criticalSum
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rcases ht x hx with he | he | he <;> rw [he] <;> ring
  rw [h.linear_test hs hn hk hb,h.constant_test hs hn hk hb,
    mul_zero,mul_zero,add_zero,add_zero] at hq
  have hp := h.cubic_positive hs hn hk hb hf
  rw [hq] at hp
  exact sub_pos.mp (pos_of_mul_pos_left hp (h.square_positive hs hn hk hb).le)

end AncientKRF.Soliton
end

import KRFRank.TailSign

/-! # Bounding the exceptional contribution by the opposite endpoint -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
variable {J : TangentJ (𝓡 n) M}

open TwoPlanes DifferentialGeometry.Geometry.Operator
open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n

local notation "Rk" => Module.finrank ℝ Eu

local notation "TM" => TangentBundle I₁ M
local notation "Tw" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; Eu, Tw⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Geodesic.Equation
open TensorNabla TensorNabla.Regularity

variable {A : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M} {θ σ a b t r : ℝ} {x p q : M}
    {u v : TangentSpace (𝓡 n) x} {hk : IsKahler G J} {h : StrictShrinker G J f}

variable [CompactSpace M]

open EntropyRigidity
variable [NeZero n]

variable [ConnectedSpace M] {d z e m : ℕ}

variable {H : FastSlice h p q r} {y : M}
open Newton
variable {c d k l s : ℝ}
variable {P Q z : M} {L B : ℝ}
variable [SigmaCompactSpace M] {S : Finset M}
variable {E : SixEnds H P Q x σ t L B} {U V : ℝ} {w : M}

theorem SixEnds.tail_cap (E : SixEnds H P Q x σ t L B)
    (R : Finset M) (hs : ∀ w ∈ R, gradFun G f w = 0 ∧ f w ≠ 3 ∧ w ≠ Q)
    (hh : ∀ w, gradFun G f w = 0 → w ≠ Q → w ∉ R → 0 ≤ tailTerm σ (f w) (coeff G w 3)) :
    ∑ w ∈ R, tailTerm σ (f w) (coeff G w 3) ≤
      4*((r+(r-B)+(r-L))^2 / (r*(r-B)*(r-L))) := by
  classical
  obtain ⟨S,hS,_,h₁⟩ := H.center_sum E.dim
  have hq := (hS Q).mpr ⟨E.upper,E.right_ne⟩
  have hsub : R ⊆ S.erase Q := by
    intro w hw
    obtain ⟨hg,hn,hne⟩ := hs w hw
    exact Finset.mem_erase.mpr ⟨hne,(hS w).mpr ⟨hg,hn⟩⟩
  let F := fun w => tailTerm σ (f w) (coeff G w 3)
  have hle : ∑ w ∈ R, F w ≤ ∑ w ∈ S.erase Q, F w := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro w hw hn
    obtain ⟨hne,hw⟩ := Finset.mem_erase.mp hw
    exact hh w ((hS w).mp hw).1 hne hn
  apply hle.trans
  have ht : ∑ w ∈ S, F w ≤ 0 := h₁ σ 3 (by simp)
  rw [← Finset.add_sum_erase _ F hq,show F Q = _ from E.tail_value] at ht
  linarith only [ht]

theorem SecondSaddle.estimate (Y : SecondSaddle E y U) (Z : SecondSaddle E.reverse z V)
    (hne : U ≠ r-B) :
    (B+(B-L)-t)^2 / (B*(B-L)*t) ≤ (r+(r-B)+(r-L))^2 / (r*(r-B)*(r-L)) := by
  classical
  obtain ⟨hu,hr⟩ := Y.large_gap hne
  have hv := Y.other Z hne
  have h₀ : f y ≠ 3 := by
    intro e
    have hi := Y.value
    rw [e,hu,sub_self,mul_zero] at hi
    linarith only [hi,E.large,E.order]
  have hcap := E.tail_cap {y} (by
    intro w hw
    rw [Finset.mem_singleton.mp hw]
    exact ⟨Y.critical,h₀,Y.distinct.2⟩)
  have hh : ∀ w, gradFun G f w = 0 → w ≠ Q → w ∉ ({y} : Finset M) →
      0 ≤ tailTerm σ (f w) (coeff G w 3) := by
    intro w hw hwq hw'
    by_cases hp : w = P
    · rw [hp,E.head_zero]
    by_cases hz : w = z
    · rw [hz]
      apply le_of_eq
      symm
      apply tailTerm_zero
      have hi := Z.value
      rw [hv] at hi
      linarith only [hi,E.order,hr,E.base.1]
    have hz' := Z.from_upper
    rw [hv] at hz'
    have ha := Y.away Z.critical (by simpa using Z.below) hz' hw hp
      (fun e => hw' (Finset.mem_singleton.mpr e)) hz
    exact E.tail_sign hw hp hwq (E.core_lower hw (E.left_strict hp) (E.right_strict hwq) ha).1
  have hi := hcap hh
  rw [Finset.sum_singleton,Y.tail_value hu] at hi
  linarith only [hi]


end Soliton
end AncientKRF
end

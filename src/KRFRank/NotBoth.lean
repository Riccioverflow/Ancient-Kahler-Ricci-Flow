import KRFRank.SaddleOffsets

/-! # Exactly one of the two intermediate spectra is complementary -/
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

theorem SecondSaddle.not_both (Y : SecondSaddle E y U) (Z : SecondSaddle E.reverse z V)
    (hu : U = r-B) (hv : V = L) : False := by
  classical
  obtain ⟨S,hS,h₀⟩ := H.strict_correction E.dim t
  let A := insert y (insert z S)
  let F := fun w => fourthCorrection t (3-f w) (coeff G w 3)
  have hsa : S ⊆ A := by intro w hw; simp [A,hw]
  have ha : ∑ w ∈ A, F w < 0 := by
    rw [← Finset.sum_subset hsa]
    · exact h₀
    intro w hw hn
    have hf : f w = 3 := by
      by_contra h'
      apply hn
      simp only [A,Finset.mem_insert] at hw
      rcases hw with rfl|rfl|hw
      · exact (hS _).mpr ⟨Y.critical,h'⟩
      · exact (hS _).mpr ⟨Z.critical,h'⟩
      exact hw
    simp [F,fourthCorrection,hf]
  have hp := hsa ((hS P).mpr ⟨E.lower,E.left_ne⟩)
  have hq := hsa ((hS Q).mpr ⟨E.upper,E.right_ne⟩)
  let T := (A.erase P).erase Q
  have hy : y ∈ T := Finset.mem_erase.mpr ⟨Y.distinct.2,Finset.mem_erase.mpr
    ⟨Y.distinct.1,by simp [A]⟩⟩
  have hz : z ∈ T := Finset.mem_erase.mpr ⟨Z.distinct.1,Finset.mem_erase.mpr
    ⟨Z.distinct.2,by simp [A]⟩⟩
  have hs : ∑ w ∈ (T.erase y).erase z, F w = 0 := by
    apply Finset.sum_eq_zero
    intro w hw
    obtain ⟨hwz,hw⟩ := Finset.mem_erase.mp hw
    obtain ⟨hwy,hw⟩ := Finset.mem_erase.mp hw
    obtain ⟨hwq,hw⟩ := Finset.mem_erase.mp hw
    obtain ⟨hwp,hw⟩ := Finset.mem_erase.mp hw
    have hm : w ∈ S := by simpa [A,hwy,hwz] using hw
    obtain ⟨hw',hf⟩ := (hS w).mp hm
    have h₁ := Z.from_upper
    have h₂ := Y.from_upper
    rw [hv] at h₁
    rw [hu] at h₂
    have ht := E.core_square hw' (E.left_strict hwp) (E.right_strict hwq) hf
      (Y.away Z.critical (by simpa using Z.below) h₁ hw' hwp hwy hwz)
      (Z.away Y.critical (by simpa using Y.below) h₂ hw' hwq hwz hwy)
    unfold F fourthCorrection
    rw [show (3-f w)^4 = ((3-f w)^2)^2 by ring,ht,show (4*t^2)^2 - 4*t^2*(4*t^2) = 0 by ring,
      zero_div]
  rw [sum_two hp hq E.ne,sum_two hy hz (Y.ne Z),hs,add_zero] at ha
  exact ha.ne (Y.cancellation Z hu hv)

omit [SigmaCompactSpace M] in
theorem SecondSaddle.other (Y : SecondSaddle E y U) (Z : SecondSaddle E.reverse z V)
    (hne : U ≠ r-B) : V = L := by
  by_contra hh
  have h₁ := (Y.large_gap hne).2
  have h₂ := (Z.large_gap (by rw [show r-(r-L) = L by ring]; exact hh)).2
  linarith only [h₁,h₂,E.base.1,E.order]


end Soliton
end AncientKRF
end
